// ---- 3D scene (trying, 2026-12-02) ----
// Everything solid is 3D: the pieces are blocks (CONFIG.blockThick thick), the logo is a raised frame the blocks sit in,
// and a low wall runs round the screen. The page's flat canvas still draws the ground (dots, shockwave, ghosts);
// a canvas on top draws the seam light and dust. Light from the top left with real cast shadows.
// The explosion is real physics (cannon-es): each piece is thrown, tumbles, hits the ground and walls, skitters and
// comes to rest flat. Reads the page's globals (W, H, R, C, CONFIG, LOOKS, pieces, TRAP, CIRCLE, CUTS...).
import * as THREE from './lib/three.module.min.js';
import * as CANNON from './lib/cannon-es.js';

const STEP = 1 / 240, REC = 2;          // physics step (s); record every REC steps (1/120 s)
const FRAME_MS = STEP * REC * 1000;
let sky, footMat, floorTint, structShadow, pocketSide, renderer, scene, root, ghostRoot, camera, light, groundShadow, logoGroup, structMats, built = null;
let shadowK = 0.2;
const ghost3d = new Map();             // ghost (from the page's list) → its glassy 3D copy
let blocks = [];                        // per piece: { full, inset, top, side, alpha (1px alpha texture for its shadow) }
let plan = null, ready = null, prepTimer = null, blend = null, frameGeo = null;
const why = {};                         // how often each rule turned a throw down (for tuning)

// ---- units: physics in meters, drawing in screen px. A block is blockThick * R px thick; call that 7.5 cm ----
function units() { const T = CONFIG.blockThick * R; return { T, S: T / 0.075, Tm: 0.075 }; }
function edge() { return CONFIG.screenWall ? CONFIG.frameInsetPx + CONFIG.frameWidthPx : CONFIG.frameInsetPx; } // inside of the screen wall (or just a margin when there's no wall), px from the screen edge
const wallW = () => CONFIG.logoWallPx;
const walls = () => CONFIG.logoStyle === 'walls'; // the logo as a raised frame; otherwise a pocket in the ground
const pocketD = T => walls() ? 0 : CONFIG.pocketDepth * T; // how deep the pocket is, px
const abs = q => ({ x: C.x + q.x * R, y: C.y + q.y * R }); // logo units → screen px

// ---- shapes ----
// the piece's true outline (with the arc cut by the circle) as points, px, relative to its center, screen y down
function outlinePoints(p) {
  const pts = [], r = CIRCLE.r * R;
  for (const q of p.outline) {
    if (q.arc) {
      const hx = p.hole.x * R, hy = p.hole.y * R;
      let sweep = q.a2 - q.a1;
      if (q.ccw) { while (sweep > 0) sweep -= 2 * Math.PI; } else { while (sweep < 0) sweep += 2 * Math.PI; }
      const n = Math.max(6, Math.ceil(Math.abs(sweep) / 0.06));
      for (let i = 1; i < n; i++) { const a = q.a1 + sweep * i / n; pts.push({ x: hx + r * Math.cos(a), y: hy + r * Math.sin(a) }); }
    } else pts.push({ x: q.x * R, y: q.y * R });
  }
  return pts;
}
function segDist(px, py, a, b) {
  const dx = b.x - a.x, dy = b.y - a.y, L = dx * dx + dy * dy || 1, t = Math.min(Math.max(((px - a.x) * dx + (py - a.y) * dy) / L, 0), 1);
  return Math.hypot(px - a.x - dx * t, py - a.y - dy * t);
}
function onCut(x, y) { // a point (logo units) lying on one of the cut lines
  for (const c of CUTS) for (let i = 0; i + 1 < c.length; i++) if (segDist(x, y, c[i], c[i + 1]) < 0.003) return true;
  return false;
}
function inPolyPts(pts, x, y) { let o = false; for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) { const a = pts[i], b = pts[j]; if ((a.y > y) !== (b.y > y) && x < (b.x - a.x) * (y - a.y) / (b.y - a.y) + a.x) o = !o; } return o; }
// the piece with its cut edges pulled in by half a crack (the cracks between pieces on the whole logo); outer edges stay put
function insetPoints(p, hw) {
  const pts = outlinePoints(p), n = pts.length, d = [], nrm = [];
  for (let i = 0; i < n; i++) {
    const a = pts[i], b = pts[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy) || 1;
    const cut = onCut(a.x / R + p.slot.x, a.y / R + p.slot.y) && onCut(b.x / R + p.slot.x, b.y / R + p.slot.y);
    let nx = -dy / L, ny = dx / L; const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
    if (!inPolyPts(pts, mx + nx * 0.5, my + ny * 0.5)) { nx = -nx; ny = -ny; } // point inward
    d.push(cut ? hw : 0); nrm.push({ x: nx, y: ny });
  }
  return pts.map((v, i) => {
    const j = (i - 1 + n) % n; if (!d[i] && !d[j]) return v;
    const a1 = { x: pts[j].x + nrm[j].x * d[j], y: pts[j].y + nrm[j].y * d[j] }, u1 = { x: v.x - pts[j].x, y: v.y - pts[j].y };
    const a2 = { x: v.x + nrm[i].x * d[i], y: v.y + nrm[i].y * d[i] }, u2 = { x: pts[(i + 1) % n].x - v.x, y: pts[(i + 1) % n].y - v.y };
    const cr = u1.x * u2.y - u1.y * u2.x;
    if (Math.abs(cr) > 1e-6 * Math.hypot(u1.x, u1.y) * Math.hypot(u2.x, u2.y)) {
      const t = ((a2.x - a1.x) * u2.y - (a2.y - a1.y) * u2.x) / cr, q = { x: a1.x + u1.x * t, y: a1.y + u1.y * t };
      if (Math.hypot(q.x - v.x, q.y - v.y) < 4 * Math.max(d[i], d[j])) return q;
    }
    const k = d[i] ? i : j; return { x: v.x + nrm[k].x * d[k], y: v.y + nrm[k].y * d[k] };
  });
}
function hull2(pts) { // convex hull, counter-clockwise (in a y-up frame)
  const a = pts.map(p => [p.x, p.y]).sort((u, v) => u[0] - v[0] || u[1] - v[1]);
  const cross = (o, b, c) => (b[0] - o[0]) * (c[1] - o[1]) - (b[1] - o[1]) * (c[0] - o[0]);
  const lo = [], up = [];
  for (const p of a) { while (lo.length >= 2 && cross(lo[lo.length - 2], lo[lo.length - 1], p) <= 0) lo.pop(); lo.push(p); }
  for (const p of a.slice().reverse()) { while (up.length >= 2 && cross(up[up.length - 2], up[up.length - 1], p) <= 0) up.pop(); up.push(p); }
  return lo.slice(0, -1).concat(up.slice(0, -1));
}
// the trapezoid pushed out by w px on every side (screen px)
function trapOut(w) {
  const P = TRAP.map(abs), n = P.length, c = P.reduce((s, q) => ({ x: s.x + q.x / n, y: s.y + q.y / n }), { x: 0, y: 0 });
  const lines = P.map((a, i) => {
    const b = P[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy);
    let nx = -dy / L, ny = dx / L; if ((a.x - c.x) * nx + (a.y - c.y) * ny < 0) { nx = -nx; ny = -ny; }
    return { a: { x: a.x + nx * w, y: a.y + ny * w }, u: { x: dx, y: dy }, n: { x: nx, y: ny }, b };
  });
  return lines.map((l, i) => { const m = lines[(i - 1 + n) % n], cr = m.u.x * l.u.y - m.u.y * l.u.x, t = ((l.a.x - m.a.x) * l.u.y - (l.a.y - m.a.y) * l.u.x) / cr; return { x: m.a.x + m.u.x * t, y: m.a.y + m.u.y * t }; });
}
const v2 = pts => pts.map(q => new THREE.Vector2(q.x, -q.y)); // screen px → world (y up)

// ---- physics: one piece at a time. Each piece's throw has the pieces worked out before it in it as solid moving obstacles
// (playing back their own throws), so it bounces off them; they don't react to it. Outcomes that would overlap at rest are thrown away ----
function staticBox(world, mat, cx, cy, cz, hx, hy, hz, yaw = 0, group = 1) {
  const b = new CANNON.Body({ mass: 0, material: mat, shape: new CANNON.Box(new CANNON.Vec3(hx, hy, hz)), collisionFilterGroup: group });
  b.position.set(cx, cy, cz); b.quaternion.setFromAxisAngle(new CANNON.Vec3(0, 0, 1), yaw); world.addBody(b);
}
function makeWorld() {
  const { S, Tm } = units();
  const world = new CANNON.World({ gravity: new CANNON.Vec3(0, 0, -9.82) });
  world.allowSleep = true; world.solver.iterations = 20;
  const groundMat = new CANNON.Material('ground'), blockMat = new CANNON.Material('block');
  world.addContactMaterial(new CANNON.ContactMaterial(groundMat, blockMat, {
    friction: CONFIG.phys3dFriction, restitution: CONFIG.phys3dBounce,
    contactEquationStiffness: CONFIG.phys3dGroundStiffness, contactEquationRelaxation: 4,
  }));
  const groundBody = new CANNON.Body({ mass: 0, material: groundMat, shape: new CANNON.Plane(), collisionFilterGroup: 4 }); world.addBody(groundBody); // group 4: the ground
  // the wall round the screen (what they bounce off)
  const fi = CONFIG.frameInsetPx / S, fw = CONFIG.frameWidthPx / S, fh = CONFIG.frameHeight * Tm, w = W / S, h = H / S;
  if (CONFIG.screenWall) {
  staticBox(world, groundMat, fi + fw / 2, -h / 2, fh / 2, fw / 2, h / 2, fh / 2);
  staticBox(world, groundMat, w - fi - fw / 2, -h / 2, fh / 2, fw / 2, h / 2, fh / 2);
  staticBox(world, groundMat, w / 2, -(fi + fw / 2), fh / 2, w / 2, fw / 2, fh / 2);
  staticBox(world, groundMat, w / 2, -(h - fi - fw / 2), fh / 2, w / 2, fw / 2, fh / 2);
  } else if (CONFIG.edgeBounce) { // invisible walls just outside the screen edges: the blocks bounce back off them
    const t = 1, eh = 2; // m
    staticBox(world, groundMat, -t / 2, -h / 2, eh / 2, t / 2, h / 2 + t, eh / 2);
    staticBox(world, groundMat, w + t / 2, -h / 2, eh / 2, t / 2, h / 2 + t, eh / 2);
    staticBox(world, groundMat, w / 2, t / 2, eh / 2, w / 2 + t, t / 2, eh / 2);
    staticBox(world, groundMat, w / 2, -h - t / 2, eh / 2, w / 2 + t, t / 2, eh / 2);
  } // no wall: throws that land off screen are just thrown again
  // the logo's raised frame (outer walls; the ring round the circle is left out: the blocks start wrapped round it)
  const P = TRAP.map(abs), cx = P.reduce((s, q) => s + q.x, 0) / P.length, cy = P.reduce((s, q) => s + q.y, 0) / P.length, lw = wallW(), fhL = CONFIG.logoWallHeight * Tm;
  if (walls()) P.forEach((a, i) => { // (the pocket style has no walls: the throw bounces on flat ground)
    const b = P[(i + 1) % P.length], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy);
    let nx = -dy / L, ny = dx / L; if ((a.x - cx) * nx + (a.y - cy) * ny < 0) { nx = -nx; ny = -ny; }
    const mx = (a.x + b.x) / 2 + nx * (lw / 2 + 2), my = (a.y + b.y) / 2 + ny * (lw / 2 + 2); // 2 px clear of the blocks, so they don't start pinned against it
    staticBox(world, groundMat, mx / S, -my / S, fhL / 2, (L + lw) / 2 / S, lw / 2 / S, fhL / 2, Math.atan2(-dy, dx), 2); // group 2: solid only once the block has popped up out of it
  });
  return { world, groundBody, blockMat };
}

function simulate(p, tries) {
  const { S, Tm } = units();
  const { world, groundBody, blockMat } = makeWorld();
  const hp = hull2(outlinePoints(p).map(q => ({ x: q.x / S, y: -q.y / S }))), n = hp.length, verts = [], faces = [];
  hp.forEach(([x, y]) => verts.push(new CANNON.Vec3(x, y, -Tm / 2)));
  hp.forEach(([x, y]) => verts.push(new CANNON.Vec3(x, y, Tm / 2)));
  faces.push([...Array(n).keys()].map(i => n + i)); faces.push([...Array(n).keys()].reverse());
  for (let i = 0; i < n; i++) { const j = (i + 1) % n; faces.push([i, j, n + j, n + i]); }
  const shape = new CANNON.ConvexPolyhedron({ vertices: verts, faces });
  const body = new CANNON.Body({ mass: 0.3, material: blockMat, shape, linearDamping: 0.02, angularDamping: 0.06, collisionFilterGroup: 16 }); // group 16: the thrown piece
  // the pieces already worked out (group 8), knocking into this one: each only once the two have come apart (they start packed together in the logo)
  world.addContactMaterial(new CANNON.ContactMaterial(blockMat, blockMat, { friction: CONFIG.knockFriction, restitution: CONFIG.knockBounce }));
  const myDelay = tries.delay || 0;
  const obs = (tries.others || []).map(o => { const k = new CANNON.Body({ mass: 0, type: CANNON.Body.KINEMATIC, material: blockMat, shape: o.shape, collisionFilterGroup: 8, collisionFilterMask: 16 }); world.addBody(k); k.collisionResponse = false; return { k, o, lead: (myDelay - o.delay) / STEP, end: o.frames.length / 7 * REC, armed: false }; });
  const qa = new CANNON.Quaternion(), qb = new CANNON.Quaternion(), dq = new CANNON.Quaternion();
  const placeObs = (step) => obs.forEach(({ k, o, lead }) => { // where that piece is at this moment of its own throw, and how it's moving
    const F = o.frames, n = F.length / 7, f = Math.min(Math.max((step + lead) / REC, 0), n - 1), i = Math.floor(f), j = Math.min(i + 1, n - 1), u = f - i, dt = REC * STEP;
    k.position.set(F[i * 7] + (F[j * 7] - F[i * 7]) * u, F[i * 7 + 1] + (F[j * 7 + 1] - F[i * 7 + 1]) * u, F[i * 7 + 2] + (F[j * 7 + 2] - F[i * 7 + 2]) * u);
    k.velocity.set((F[j * 7] - F[i * 7]) / dt, (F[j * 7 + 1] - F[i * 7 + 1]) / dt, (F[j * 7 + 2] - F[i * 7 + 2]) / dt);
    qa.set(F[i * 7 + 3], F[i * 7 + 4], F[i * 7 + 5], F[i * 7 + 6]); qb.set(F[j * 7 + 3], F[j * 7 + 4], F[j * 7 + 5], F[j * 7 + 6]); qa.slerp(qb, u, k.quaternion);
    qa.conjugate(dq); qb.mult(dq, dq); if (dq.w < 0) { dq.x = -dq.x; dq.y = -dq.y; dq.z = -dq.z; dq.w = -dq.w; }
    const sh = Math.hypot(dq.x, dq.y, dq.z), ang = 2 * Math.atan2(sh, dq.w), m = sh > 1e-9 ? ang / sh / dt : 0;
    k.angularVelocity.set(dq.x * m, dq.y * m, dq.z * m);
  });
  body.allowSleep = true; body.sleepSpeedLimit = 0.06; body.sleepTimeLimit = 0.2;
  const s = toScreen(p.slot);
  body.position.set(s.x / S, -s.y / S, Tm / 2 + 0.001);
  const rnd = Math.random, out = Math.atan2(-p.slot.y, p.slot.x) + (rnd() * 2 - 1) * CONFIG.phys3dAimJitter;
  const vh = tries.vh * (0.85 + rnd() * 0.3), vz = CONFIG.phys3dUp * (0.85 + rnd() * 0.3);
  body.velocity.set(Math.cos(out) * vh, Math.sin(out) * vh, vz);
  const ta = rnd() * Math.PI * 2, spin = CONFIG.phys3dTumble * (0.7 + rnd() * 0.6);
  body.angularVelocity.set(Math.cos(ta) * spin, Math.sin(ta) * spin, (rnd() < 0.5 ? -1 : 1) * CONFIG.phys3dSpin * (0.6 + rnd() * 0.8));
  const groundAt = Math.round((CONFIG.groundDelayMs || 0) / 1000 / STEP), frameAt = Math.round(0.1 / STEP);
  body.collisionFilterMask = 1 | 8 | (groundAt ? 0 : 4); // the logo's frame doesn't count yet: the block pops straight up out of its socket first (and, with a hard spin, clear of the ground)
  world.addBody(body);
  const frames = [], presses = [], hits = [], slide = [], rolls = []; let lastRoll = -99, rolling = false; let groundOn = !groundAt; let firstHit = -1, restAt = -1, lastHit = -99, knocks = [], lastKnock = -99, sleepFrom = -1; // knocks: [frame, speed] it struck another piece; // rolls: [frame, speed] a piece tipping over one of its edges while touching the ground (not a strike). hits: [frame, x, y, speed, contact, thud] where it struck the ground. contact: 0 face, 1 edge, 2 corner (for the clatter sound); thud: 1 for the final thud onto its face. slide: how fast it's sliding along the ground (m/s), each recorded frame
  const vw = new CANNON.Vec3(), zUp = new CANNON.Vec3(0, 0, 1), upC = new CANNON.Vec3();
  const contactNow = () => { // how it's touching the ground: flat on a face, along an edge, or on a corner
    body.quaternion.vmult(zUp, upC); if (Math.abs(upC.z) > Math.cos(CONFIG.clatterFaceDeg * Math.PI / 180)) return 0;
    const zs = verts.map(v => body.quaternion.vmult(v, vw).z).sort((a, b) => a - b);
    return zs[1] - zs[0] < CONFIG.clatterEdgeT * Tm ? 1 : 2; // two corners down together: an edge
  };
  const maxSteps = Math.round(CONFIG.phys3dMaxMs / 1000 / STEP);
  // heavy landing: once a piece near the ground is moving slower than heavyLandSpeed (at any angle), the ground stops
  // being bouncy for it, so the tip-over at the end can't hop. When its face then meets the ground (within heavyFlatDeg
  // of flat) it lands dead: the weight soaks up the tip, and its slide slows.
  const zAx = new CANNON.Vec3(0, 0, 1), upNow = new CANNON.Vec3(), flatSin = Math.sin((CONFIG.heavyFlatDeg ?? 12) * Math.PI / 180); // 0: never (off)
  const reach = Math.max(...hp.map(([x, y]) => Math.hypot(x, y))), cm = world.contactmaterials[0]; let thud = -1, thudDone = false, faceV = -1; // faceV: the face landing still to be recorded (its speed)
  for (let step = 0; step < maxSteps; step++) {
    if (CONFIG.heavyLandSpeed > 0 && groundOn) {
      body.quaternion.vmult(zAx, upNow);
      const tiltSin = Math.sqrt(Math.max(0, 1 - upNow.z * upNow.z)), low = body.position.z - Tm / 2 * Math.abs(upNow.z) - reach * tiltSin; // its lowest point, roughly
      const w = body.angularVelocity, fast = Math.hypot(body.velocity.x, body.velocity.y, body.velocity.z) + Math.hypot(w.x, w.y) * reach; // fastest a point is moving
      if (thud < 0 && low < 0.02 && fast < CONFIG.heavyLandSpeed) { thud = step; cm.restitution = 0; } // dead ground from here on
      if (thud >= 0 && !thudDone && tiltSin < flatSin && low < 0.004) { // the face meets the ground
        thudDone = true; faceV = Math.max(0, -body.velocity.z) + Math.hypot(w.x, w.y) * reach; w.x = 0; w.y = 0; if (body.velocity.z > 0) body.velocity.z = 0;
        body.velocity.x *= CONFIG.heavySlide; body.velocity.y *= CONFIG.heavySlide; w.z *= CONFIG.heavySlide;
      }
    }
    if (obs.length) placeObs(step);
    world.step(STEP);
    for (const b of obs) if (!b.armed && step + b.lead > 0 && !world.contacts.some(eq => (eq.bi === b.k || eq.bj === b.k))) b.k.collisionResponse = b.armed = true; // apart now: solid to each other from here on
    if (!groundOn && step >= groundAt) { // the ground comes on once the whole block is above it (switching it on with a corner underneath would shove the block out: a false hit, and a kick)
      const lowest = Math.min(...verts.map(v => body.quaternion.vmult(v, vw).z)) + body.position.z;
      if (lowest > 0.001 || step >= groundAt + Math.round(0.3 / STEP)) { body.collisionFilterMask |= 4; groundOn = true; }
    }
    if (step === frameAt) body.collisionFilterMask |= 2; // clear of it now
    if (step % REC === 0) {
      frames.push(body.position.x, body.position.y, body.position.z, body.quaternion.x, body.quaternion.y, body.quaternion.z, body.quaternion.w);
      const pr = [];
      for (const eq of world.contacts) {
        const me = eq.bi === body ? 'i' : eq.bj === body ? 'j' : null; if (!me || !eq.enabled) continue;
        const other = me === 'i' ? eq.bj : eq.bi, r = me === 'i' ? eq.ri : eq.rj, hit = Math.abs(eq.getImpactVelocityAlongNormal());
        if (firstHit < 0 && hit > 0.4) firstHit = frames.length / 7 - 1;
        if (other.collisionFilterGroup === 8 && hit > CONFIG.knockMinSpeed && frames.length / 7 - 1 - lastKnock > 8) { lastKnock = frames.length / 7 - 1; knocks.push([lastKnock, hit]); } // knocked into another piece
        if (other !== groundBody) continue; // dents only in the ground
        pr.push((body.position.x + r.x) * S, -(body.position.y + r.y) * S, hit);
      }
      presses.push(pr);
      slide.push(pr.length ? Math.hypot(body.velocity.x, body.velocity.y) : 0);
      const fi = frames.length / 7 - 1; let best = -1; for (let k = 2; k < pr.length; k += 3) if (best < 0 || pr[k] > pr[best + 2]) best = k - 2;
      if (best >= 0 && pr[best + 2] > CONFIG.impactMinSpeed && fi - lastHit > 8) { hits.push([fi, pr[best], pr[best + 1], pr[best + 2], contactNow(), 0]); lastHit = fi; } // a fresh strike (not the same one carrying on)
      if (faceV >= 0) { // the final thud onto its face: always a ripple, the whole face's outline (it replaces a strike just before it, so there's one ripple, not two)
        if (hits.length && fi - lastHit <= 8) hits.pop();
        hits.push([fi, body.position.x * S, -body.position.y * S, Math.max(faceV, CONFIG.faceRippleMinSpeed), 0, 1]); lastHit = fi; faceV = -1; // a face hit, and the final thud
      }
      { // rolling over an edge: an edge on the ground, turning about it (not just struck)
        const w = body.angularVelocity, spin = Math.hypot(w.x, w.y) * reach; // how fast its far side swings over (m/s)
        const now = pr.length > 0 && spin > CONFIG.rollMinSpeed && contactNow() === 1;
        if (now && !rolling && lastHit >= 0 && fi - lastHit > 6 && fi - lastRoll > CONFIG.rollGapFrames) { rolls.push([fi, spin]); lastRoll = fi; }
        rolling = now;
      }
    }
    if (body.sleepState === CANNON.Body.SLEEPING) { // at rest; stop once the other pieces have stopped too (one could still knock into it)
      if (sleepFrom < 0) sleepFrom = frames.length / 7 - 1;
      if (obs.every(b => step + b.lead >= b.end)) { restAt = sleepFrom; break; }
    } else sleepFrom = -1;
  }
  const up = body.quaternion.vmult(new CANNON.Vec3(0, 0, 1)), ax = body.quaternion.vmult(new CANNON.Vec3(1, 0, 0));
  const end = toLogo(body.position.x * S, -body.position.y * S);
  return { frames, presses, hits, slide, rolls, knocks, shape, delay: myDelay, firstHit, restAt, thud: thud < 0 ? -1 : Math.floor(thud / REC), flat: up.z > 0.995, end, yaw: Math.atan2(ax.y, ax.x), travel: Math.hypot(end.x - p.slot.x, end.y - p.slot.y) };
}
// the piece (center s, turned ang clockwise) clear of the logo and its frame: none of it inside, the logo not under it
function offLogo(p, s, ang) {
  const c = Math.cos(ang), sn = Math.sin(ang), clear = trapOut(wallW() + 6), pts = outlinePoints(p);
  if (inPolyPts(clear, s.x, s.y)) return false;
  if (pts.some(q => inPolyPts(clear, s.x + q.x * c - q.y * sn, s.y + q.x * sn + q.y * c))) return false;
  return !clear.some(w => { const dx = w.x - s.x, dy = w.y - s.y; return inPolyPts(pts, dx * c + dy * sn, -dx * sn + dy * c); });
}
// every corner of the piece (center s, turned ang clockwise) at least edge() px inside the screen
function onScreen(p, s, ang) {
  const c = Math.cos(ang), sn = Math.sin(ang), m = CONFIG.edgeBounce ? 1 : edge(); // bouncing off the edges, it may come to rest against one
  return outlinePoints(p).every(q => { const x = s.x + q.x * c - q.y * sn, y = s.y + q.x * sn + q.y * c; return x > m && x < W - m && y > m && y < H - m; });
}
// the scatter rules: inside the walls, off the logo, far enough from its slot, not on another piece
function okSpot(p, r, others) {
  const gap = 0.08, s = toScreen(r.end), b = p.bound * R * 0.5 + edge(), no = k => { why[k] = (why[k] || 0) + 1; return false; }; // resting against the wall is fine
  if (r.restAt < 0) return no('still moving');
  if (!r.flat) return no('not right side up');
  if (CONFIG.screenWall) { if (s.x < b || s.x > W - b || s.y < b || s.y > H - b) return no('over or in the wall'); }
  else if (!onScreen(p, s, -r.yaw)) return no('off screen'); // no wall: the whole block has to land on screen
  if (outlineDistance(r.end.x, r.end.y) < p.bound + gap + wallW() / R) return no('on the logo');
  if (!offLogo(p, s, -r.yaw)) return no('in the logo');
  const turn = Math.abs(Math.atan2(Math.sin(r.yaw), Math.cos(r.yaw))); if (turn < CONFIG.minStartAngleDeg * Math.PI / 180) return no('turned too little'); // so it has a good way to turn back
  if (Math.hypot(r.end.x - p.slot.x, r.end.y - p.slot.y) < CONFIG.minSlotDistInRadii) return no('too near its slot');
  if (others.some(o => Math.hypot(r.end.x - o.end.x, r.end.y - o.end.y) < p.bound + o.bound + gap)) return no('on another piece');
  return true;
}
const sizeKey = () => [W, H, R].join('x');
function makePlan() {
  const t0 = performance.now(), out = [], placed = []; let fallbacks = 0;
  for (const p of pieces) {
    const s = toScreen(p.slot), ang = Math.atan2(-p.slot.y, p.slot.x), ux = Math.cos(ang), uy = -Math.sin(ang), e = edge();
    const tx = ux > 0 ? (W - e - s.x) / ux : ux < 0 ? (e - s.x) / ux : Infinity, ty = uy > 0 ? (H - e - s.y) / uy : uy < 0 ? (e - s.y) / uy : Infinity;
    const far = Math.min(tx, ty) / R, want = CONFIG.minSlotDistInRadii + (far - CONFIG.minSlotDistInRadii) * (0.25 + Math.random() * 0.5);
    let vh = CONFIG.phys3dOut, best = null, firstFlat = null; const delay = Math.random() * (CONFIG.explodeStaggerMs || 0) / 1000; // when it leaves (s after the click)
    for (let k = 0; k < CONFIG.phys3dTries; k++) {
      const r = simulate(p, { vh, delay, others: placed });
      if (okSpot(p, r, placed)) { best = r; break; }
      if (r.flat && r.restAt >= 0 && (!firstFlat || Math.abs(Math.sin(r.yaw / 2)) > Math.abs(Math.sin(firstFlat.yaw / 2)))) { const q = toScreen(r.end), e = edge(); if ((CONFIG.screenWall ? (q.x > e && q.x < W - e && q.y > e && q.y < H - e) : onScreen(p, q, -r.yaw)) && offLogo(p, q, -r.yaw)) firstFlat = r; } // fallback: the most-turned one that's flat, on screen and off the logo
      if (r.restAt >= 0 && !CONFIG.edgeBounce) vh *= Math.min( // (bouncing off the edges: always full power)
        Math.max(want / Math.max(r.travel, 0.2), 0.7), 1.4);
    }
    if (!best) { best = firstFlat; fallbacks++; }
    if (!best) return null;
    best.bound = p.bound; placed.push(best); out[p.id] = best;
  }
  out.ms = performance.now() - t0; out.fallbacks = fallbacks; out.key = sizeKey();
  return out;
}
function prepare() { // work the throw out ahead of time (while the logo just sits there), so the click doesn't stall
  clearTimeout(prepTimer);
  prepTimer = setTimeout(() => { if (phase === 'intro' || phase === 'done') ready = makePlan(); }, 400);
}

// ---- building the scene ----
function extrude(pts, depth, holes = []) {
  // outline counter-clockwise, holes clockwise (y up), or the hole's walls face into the wall and vanish
  const area = q => q.reduce((t, a, i) => { const b = q[(i + 1) % q.length]; return t + a.x * b.y - b.x * a.y; }, 0);
  const wind = (q, ccw) => (area(q) > 0) === ccw ? q : q.slice().reverse();
  const sh = new THREE.Shape(wind(v2(pts), true)); holes.forEach(h => sh.holes.push(new THREE.Path(wind(v2(h), false))));
  return depth == null ? sh : new THREE.ExtrudeGeometry(sh, { depth, bevelEnabled: false, curveSegments: 48 });
}
// a see-through layer on a top face that only shows the shadows falling on it (the tops themselves are flat color)
function topShadow(pts, holes, z, mat) {
  const g = new THREE.ShapeGeometry(extrude(pts, null, holes)); g.translate(0, 0, z + 0.05);
  const m = new THREE.Mesh(g, mat); m.receiveShadow = true; m.castShadow = false; return m;
}
function circlePts(cx, cy, r, n = 96) { return [...Array(n).keys()].map(i => ({ x: cx + r * Math.cos(i / n * 2 * Math.PI), y: cy + r * Math.sin(i / n * 2 * Math.PI) })); }
function build() {
  const { T } = units();
  if (!renderer) {
    renderer = new THREE.WebGLRenderer({ alpha: true, antialias: true });
    renderer.setClearColor(0x000000, 0);
    renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    const el = renderer.domElement; el.id = 'c3d';
    Object.assign(el.style, { position: 'fixed', left: '0', top: '0', pointerEvents: 'none' });
    document.getElementById('c').after(el);
    scene = new THREE.Scene();
    sky = new THREE.HemisphereLight(0xffffff, 0x000000, 1); sky.position.set(0, 0, 1); scene.add(sky); // soft light from the whole sky: full on flat tops, half on walls, none from below
    light = new THREE.DirectionalLight(0xffffff, 1.6); light.castShadow = true; scene.add(light); scene.add(light.target);
    root = new THREE.Group(); root.matrixAutoUpdate = false; scene.add(root); // the slight camera tilt: higher things shift up the screen
    groundShadow = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.ShadowMaterial({ opacity: 0.2 })); groundShadow.receiveShadow = true; groundShadow.renderOrder = -10; root.add(groundShadow); // the ground (and its shadows) draws first, so see-through blocks show the shadow under them
    structMats = [new THREE.MeshBasicMaterial(), new THREE.MeshLambertMaterial()];
    structShadow = new THREE.ShadowMaterial({ transparent: true, depthWrite: false });
    floorTint = new THREE.MeshBasicMaterial({ transparent: true, depthWrite: false });
    footMat = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false, side: THREE.DoubleSide });
    pocketSide = new THREE.MeshBasicMaterial({ vertexColors: true, shadowSide: THREE.BackSide }); // shaded by hand (see shadeWalls): bright facing the light, dark facing away groundShadow.material.shadowSide = THREE.BackSide; // the slab casts from its underside (no speckle on its top)
    logoGroup = new THREE.Group(); root.add(logoGroup);
    ghostRoot = new THREE.Group(); root.add(ghostRoot);
  }
  renderer.setPixelRatio(dpr); renderer.setSize(W, H);
  const tilt = CONFIG.camTilt || 0; // block tops stay put (so what you see is what you grab); lower things sit a little lower on screen
  root.matrix.identity(); root.matrixWorldNeedsUpdate = true; // (the tilt is in the camera, below, so lighting sees the true shapes)
  // camera straight above the middle; the tops of blocks lying on the ground line up exactly with the flat page
  const D = CONFIG.cam3dDist * H;
  camera = new THREE.PerspectiveCamera(2 * Math.atan(H / 2 / D) * 180 / Math.PI, W / H, 10, D * 4);
  camera.position.set(C.x, -C.y, T + D); camera.lookAt(C.x, -C.y, 0); camera.updateMatrixWorld();
  if (tilt) { // tip the view: higher things shift up the screen; block tops resting on the ground stay put
    const sh = new THREE.Matrix4().set(1, 0, 0, 0, 0, 1, tilt, -tilt * T, 0, 0, 1, 0, 0, 0, 0, 1);
    camera.projectionMatrix.multiply(camera.matrixWorldInverse).multiply(sh).multiply(camera.matrixWorld);
    camera.projectionMatrixInverse.copy(camera.projectionMatrix).invert();
  }
  const [lx, ly] = CONFIG.blockLight, ll = Math.hypot(lx, ly), k = CONFIG.lightSlope, dist = 3000;
  // calibrated so flat ground facing up comes out exactly its own color (sky + light = 1); walls then come out darker or lighter by angle.
  // (three.js lights are in physical units: ×π)
  const sun = CONFIG.sunShare, upCos = 1 / Math.hypot(1, k);
  sky.intensity = (1 - sun) * Math.PI; light.intensity = sun / upCos * Math.PI;
  light.target.position.set(C.x, -C.y, 0);
  light.position.set(C.x + lx / ll * k * dist, -C.y - ly / ll * k * dist, dist);
  const sc = light.shadow.camera, ext = Math.max(W, H) * 0.75;
  sc.left = -ext; sc.right = ext; sc.top = ext; sc.bottom = -ext; const Ld = Math.hypot(k * dist, dist); sc.near = Math.max(Ld - 1500, 10); sc.far = Ld + 1500; sc.updateProjectionMatrix(); // tight depth range: a small bias goes a long way
  light.shadow.mapSize.set(2048, 2048); light.shadow.bias = -0.00012; // small, so a wall's shadow starts right at its base (a bigger one left a light line between them)
  groundShadow.scale.set(W * 3, H * 3, 1); groundShadow.position.set(C.x, -C.y, 0);
  // clear out the old structure and blocks
  [...logoGroup.children].forEach(m => { logoGroup.remove(m); m.geometry?.dispose(); });
  root.children.filter(m => m.userData.wall).forEach(m => { root.remove(m); m.geometry.dispose(); });
  ghost3d.forEach((g, k) => dropGhost(k));
  // the wall round the screen
  const fi = CONFIG.frameInsetPx, e = edge(), rect = (a, b, c, d) => [{ x: a, y: b }, { x: c, y: b }, { x: c, y: d }, { x: a, y: d }];
  const wall = new THREE.Mesh(extrude(rect(fi, fi, W - fi, H - fi), CONFIG.frameHeight * T, [rect(e, e, W - e, H - e)]), structMats);
  wall.castShadow = wall.receiveShadow = true; wall.userData.wall = true; if (CONFIG.screenWall) root.add(wall); else wall.geometry.dispose();
  // the logo: a raised frame round the trapezoid and a ring round the circle, as tall as the blocks so they sit flush
  const wallH = CONFIG.logoWallHeight * T, cc = abs(CIRCLE.c), cr = CIRCLE.r * R;
  if (walls()) {
    const ring = new THREE.Mesh(extrude(trapOut(wallW()), wallH, [TRAP.map(abs)]), structMats);
    const pillar = new THREE.Mesh(extrude(circlePts(cc.x, cc.y, cr), wallH, [circlePts(cc.x, cc.y, cr - wallW())]), structMats);
    [ring, pillar].forEach(m => { m.castShadow = m.receiveShadow = true; logoGroup.add(m); });
    ring.add(topShadow(trapOut(wallW()), [TRAP.map(abs)], wallH, structShadow));
    pillar.add(topShadow(circlePts(cc.x, cc.y, cr), [circlePts(cc.x, cc.y, cr - wallW())], wallH, structShadow));
    groundShadow.visible = true;
  } else {
    // the pocket: the ground is a slab one block deep with the logo cut out of it (the circle stays as ground).
    // Its top only shows shadows (the flat page is the ground's color); its cut edges are the pocket's walls.
    const dep = pocketD(T), big = [{ x: -W, y: -H }, { x: 2 * W, y: -H }, { x: 2 * W, y: 2 * H }, { x: -W, y: 2 * H }], mats = [groundShadow.material, pocketSide];
    const slab = new THREE.Mesh(shadeWalls(extrude(big, dep, [TRAP.map(abs)])), mats), island = new THREE.Mesh(shadeWalls(extrude(circlePts(cc.x, cc.y, cr), dep)), mats);
    const floor = new THREE.Mesh(new THREE.ShapeGeometry(extrude(TRAP.map(abs), null, [circlePts(cc.x, cc.y, cr)])), groundShadow.material);
    [slab, island].forEach(m => { m.position.z = -dep; m.castShadow = m.receiveShadow = true; m.renderOrder = -10; logoGroup.add(m); });
    floor.position.z = -dep + 0.05; floor.receiveShadow = true; floor.renderOrder = -10; logoGroup.add(floor);
    const tint = new THREE.Mesh(floor.geometry.clone(), floorTint); tint.position.z = -dep + 0.02; tint.renderOrder = -11; logoGroup.add(tint); // the floor: a touch different (it gets less sky)
    logoGroup.add(footShade(TRAP.map(abs), 1, -dep + 0.1), footShade(circlePts(cc.x, cc.y, cr), -1, -dep + 0.1));
    groundShadow.visible = false; // the slab's top is the ground now
  }
  // the blocks: the whole piece, and the piece with cracks along its cuts (on the whole logo and when clicked in)
  const hw = scaled(CONFIG.introGap3dPx ?? CONFIG.introGapPx) / 2 * R;
  blocks = []; pieces.forEach(p => { blocks[p.id] = (() => {
    const top = new THREE.MeshBasicMaterial({ transparent: true, shadowSide: THREE.FrontSide }), side = new THREE.MeshLambertMaterial({ transparent: true, shadowSide: THREE.FrontSide }); // cast from the lit side: its underside sits right on the ground, so it'd leave the ground under it unshaded
    const alpha = new THREE.DataTexture(new Uint8Array([255, 255, 255, 255]), 1, 1); alpha.needsUpdate = true;
    const depth = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking, alphaHash: true, alphaMap: alpha }); // faint blocks cast faint shadows
    const rim = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false }), shade = new THREE.ShadowMaterial({ transparent: true, depthWrite: false });
    const mk = pts => { const g = extrude(pts, T); g.translate(0, 0, -T / 2); const m = new THREE.Mesh(g, [top, side]); m.castShadow = true; m.receiveShadow = true; m.customDepthMaterial = depth; m.add(new THREE.Mesh(rimGeo(pts, T), rim)); m.add(topShadow(pts, [], T / 2, shade)); logoGroup.add(m); return m; }; // children: [rim, shadow layer]
    const full = mk(outlinePoints(p));
    return { full, inset: hw > 0 ? mk(insetPoints(p, hw)) : null, top, side, alpha, rim, shade, edges: new THREE.EdgesGeometry(full.geometry, 25), outerEdges: outerOnly(new THREE.EdgesGeometry(full.geometry, 25), p), a: 1 };
  })(); }); // by piece id: picking a piece up moves it to the end of the list
  // for "is this block over the frame?": the frame's band, and points along the middle of its walls
  const lw = wallW(), mid = trapOut(lw / 2), line = [];
  mid.forEach((a, i) => { const b = mid[(i + 1) % mid.length], n = Math.ceil(Math.hypot(b.x - a.x, b.y - a.y) / 5); for (let k = 0; k < n; k++) line.push({ x: a.x + (b.x - a.x) * k / n, y: a.y + (b.y - a.y) * k / n }); });
  line.push(...circlePts(cc.x, cc.y, cr - lw / 2, 120));
  frameGeo = { outer: trapOut(lw - 1), inner: trapOut(1), cc, rIn: cr - lw + 1, rOut: cr - 1, line };
  built = { W, H, R, dpr };
}
// the block's edges without the ones along its cuts (for the whole-logo ghost: no seams)
function outerOnly(eg, p) {
  const a = eg.attributes.position.array, keep = [], cut = (x, y) => onCut(x / R + p.slot.x, -y / R + p.slot.y);
  for (let i = 0; i < a.length; i += 6) if (!(cut(a[i], a[i + 1]) && cut(a[i + 3], a[i + 4]))) keep.push(...a.slice(i, i + 6));
  eg.dispose(); const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(keep, 3)); return g;
}
// a thin strip just inside the top edge: bright where the edge faces the light, dark where it faces away
function rimGeo(pts, T) {
  const P = v2(pts), n = P.length, w = CONFIG.rimPx, z = T / 2 + 0.2, [lx, ly] = CONFIG.blockLight, ll = Math.hypot(lx, ly), Lx = lx / ll, Ly = -ly / ll;
  const ccw = P.reduce((t, a, i) => { const b = P[(i + 1) % n]; return t + a.x * b.y - b.x * a.y; }, 0) > 0;
  const pos = [], col = [];
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy); if (L < 1e-6) continue;
    let nx = dy / L, ny = -dx / L; if (!ccw) { nx = -nx; ny = -ny; } // outward
    const f = nx * Lx + ny * Ly, c = f > 0 ? [1, 1, 1, f * CONFIG.rimLitOpacity] : [0, 0, 0, -f * CONFIG.rimDarkOpacity];
    const a2 = [a.x - nx * w, a.y - ny * w], b2 = [b.x - nx * w, b.y - ny * w];
    pos.push(a.x, a.y, z, b.x, b.y, z, b2[0], b2[1], z, a.x, a.y, z, b2[0], b2[1], z, a2[0], a2[1], z);
    for (let k = 0; k < 6; k++) col.push(...c);
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 4));
  return g;
}
// ---- ghosts: a glassy copy of the block (or the whole logo) that grows, rises and fades ----
function dropGhost(g) { const o = ghost3d.get(g); if (!o) return; ghostRoot.remove(o.group); o.fill.dispose(); o.line.dispose(); ghost3d.delete(g); }
function syncGhosts(now, look, logoScale) {
  const list = (CONFIG.ghost3D && typeof ghosts !== 'undefined') ? ghosts : [], live = new Set(list), { T } = units();
  [...ghost3d.keys()].forEach(g => { if (!live.has(g)) dropGhost(g); });
  const ink = new THREE.Color(`rgb(${look.ink})`);
  for (const g of list) {
    let o = ghost3d.get(g);
    if (!o) {
      const fill = new THREE.MeshBasicMaterial({ transparent: true, depthWrite: false }), line = new THREE.LineBasicMaterial({ transparent: true, depthWrite: false }), group = new THREE.Group();
      const add = (p, x, y, whole) => { const b = blocks[p.id], m = new THREE.Mesh(b.full.geometry, fill), l = new THREE.LineSegments(whole ? b.outerEdges : b.edges, line); m.position.set(x, y, 0); l.position.set(x, y, 0); group.add(m, l); };
      if (g.piece) add(g.piece, 0, 0); else pieces.forEach(p => { const s = toScreen(p.slot); add(p, s.x - C.x, -(s.y - C.y), true); });
      ghostRoot.add(group); o = { group, fill, line }; ghost3d.set(g, o);
    }
    const t = Math.min(Math.max((now - g.start) / CONFIG.ghostMs, 0), 1), size = CONFIG.ghostScaleSoft + (CONFIG.ghostScale - CONFIG.ghostScaleSoft) * g.strength;
    const grow = 1 + (size - 1) * ease(t), a = (g.light || !g.piece ? CONFIG.ghostOpacity : CONFIG.ghostFlatOpacity) * (1 - t);
    o.fill.color.copy(ink); o.line.color.copy(ink); o.fill.opacity = a * CONFIG.ghost3dFill; o.line.opacity = a * CONFIG.ghost3dLine;
    const z = T / 2 - (g.piece && !g.light ? 0 : pocketD(T)) + ease(t) * CONFIG.ghost3dRise * T;
    if (g.piece) { const s = toScreen(g.pos); o.group.position.set(s.x, -s.y, z); o.group.quaternion.copy(zq(g.angle)); o.group.scale.set(grow, grow, 1); }
    else { const k = grow * logoScale; o.group.position.set(C.x, -C.y, z); o.group.quaternion.identity(); o.group.scale.set(k, k, 1); }
  }
  ghostRoot.visible = true;
}
// faked light on the pocket's walls, by which way each faces: CONFIG.wallLit facing the light, CONFIG.wallDark facing away (times the ground color)
function shadeWalls(g) {
  const n = g.attributes.normal, col = new Float32Array(n.count * 3), [lx, ly] = CONFIG.blockLight, ll = Math.hypot(lx, ly), c = new THREE.Color();
  for (let i = 0; i < n.count; i++) {
    const nx = n.getX(i), ny = n.getY(i), h = Math.hypot(nx, ny);
    let v = 1;
    if (h > 0.5) { const d = (nx * lx / ll - ny * ly / ll) / h; v = CONFIG.wallDark + (CONFIG.wallLit - CONFIG.wallDark) * (d + 1) / 2; }
    c.setRGB(v, v, v, THREE.SRGBColorSpace); col[i * 3] = c.r; col[i * 3 + 1] = c.g; col[i * 3 + 2] = c.b;
  }
  g.setAttribute('color', new THREE.BufferAttribute(col, 3)); return g;
}
// soft darkening on the pocket's floor along the foot of its walls (corners get less light); starts just under the wall so no seam shows.
// dir +1: the strip goes into the polygon (the trapezoid); -1: out of it (round the circle)
function footShade(pts, dir, z) {
  const P = v2(pts), n = P.length, w = CONFIG.pocketFootPx, a0 = CONFIG.pocketFootOpacity, pos = [], col = [];
  const ccw = P.reduce((t, a, i) => { const b = P[(i + 1) % n]; return t + a.x * b.y - b.x * a.y; }, 0) > 0;
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy); if (L < 1e-6) continue;
    let nx = -dy / L, ny = dx / L; if (!ccw) { nx = -nx; ny = -ny; } nx *= dir; ny *= dir; // pointing into the pocket
    const q = (p, d) => [p.x + nx * d, p.y + ny * d];
    const [a0x, a0y] = q(a, -1.5), [b0x, b0y] = q(b, -1.5), [a1x, a1y] = q(a, w), [b1x, b1y] = q(b, w);
    pos.push(a0x, a0y, z, b0x, b0y, z, b1x, b1y, z, a0x, a0y, z, b1x, b1y, z, a1x, a1y, z);
    col.push(0, 0, 0, a0, 0, 0, 0, a0, 0, 0, 0, 0, 0, 0, 0, a0, 0, 0, 0, 0, 0, 0, 0, 0);
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 4));
  const m = new THREE.Mesh(g, footMat); m.renderOrder = -9; return m;
}
// where a ripple starts: the shape where the block meets the ground at that frame of the throw (screen px).
// The ground gives a little (squish): it's the part of the block within `squish` px of its lowest point, seen from above.
// Flat landing = the whole piece; on an edge = a sliver along it; on a corner = a small triangle.
function footprint(p, r, i, speed, whole) { // whole: the final thud onto its face, the full face
  const F = r.frames, { S, T } = units(), q = new THREE.Quaternion(F[i * 7 + 3], F[i * 7 + 4], F[i * 7 + 5], F[i * 7 + 6]);
  const e = new THREE.Matrix4().makeRotationFromQuaternion(q).elements, px = F[i * 7] * S, py = F[i * 7 + 1] * S;
  if (p._ptsR !== R) { p._pts = outlinePoints(p); p._ptsR = R; }
  const pts = p._pts.map(o => ({ u: o.x, v: -o.y })); // the outline in the block's own frame (y up)
  const ws = e[10] >= 0 ? -T / 2 : T / 2; // which face is underneath
  const low = q2 => e[2] * q2.u + e[6] * q2.v + e[10] * ws; // height of the block's underside at that spot (relative)
  const zMin = Math.min(...pts.map(low)), squish = whole ? Infinity : CONFIG.rippleSquishT * T * (0.5 + 0.5 * Math.min(speed / CONFIG.impactFullSpeed, 1));
  const inside = q2 => low(q2) <= zMin + squish, out = []; // keep the part within `squish` of the lowest point (one straight cut through the outline)
  for (let k = 0; k < pts.length; k++) {
    const a = pts[k], b = pts[(k + 1) % pts.length], ia = inside(a), ib = inside(b);
    if (ia) out.push(a);
    if (ia !== ib) { const la = low(a) - zMin - squish, lb = low(b) - zMin - squish, t = la / (la - lb); out.push({ u: a.u + (b.u - a.u) * t, v: a.v + (b.v - a.v) * t }); }
  }
  return out.map(o => ({ x: px + e[0] * o.u + e[4] * o.v + e[8] * ws, y: -(py + e[1] * o.u + e[5] * o.v + e[9] * ws) })); // laid down on the ground, screen px
}
function ensure() { if (!built || built.W !== W || built.H !== H || built.R !== R || built.dpr !== dpr) build(); }

// ---- colors for the look ----
function paint(look) {
  const dark = look.ink.split(',')[0] > 128; // light pieces on black
  structMats[0].color.set(look.structTop); structMats[1].color.set(look.structSide); pocketSide.color.set(look.structSide);
  sky.groundColor.set(look.bg).multiplyScalar(CONFIG.bounceLight); // light bounced up off the ground onto sides and undersides
  const pf = look.pocketFloor || [0, 0, 0, 0]; floorTint.color.setRGB(pf[0] / 255, pf[1] / 255, pf[2] / 255, THREE.SRGBColorSpace); floorTint.opacity = pf[3];
  groundShadow.material.opacity = structShadow.opacity = look.shadow3d; shadowK = look.shadow3d;
  const ink = new THREE.Color(`rgb(${look.ink})`);
  blocks.forEach(b => { b.top.color.copy(ink); b.side.color.set(look.pieceSide); });
  return dark;
}
function setAlpha(b, a) {
  const sa = 1 - (1 - a) * (1 - CONFIG.sideSolid); // faint blocks keep more solid sides (and shadow), so they still read as blocks
  b.top.opacity = a; b.side.opacity = sa; b.rim.opacity = a; b.shade.opacity = shadowK * a;
  const v = Math.round(sa * 255);
  if (b.alpha.image.data[0] !== v) { b.alpha.image.data.fill(v, 0, 3); b.alpha.needsUpdate = true; }
}
function frameAt(r, ms) {
  const n = r.frames.length / 7, f = Math.min(Math.max(ms / FRAME_MS, 0), n - 1), i = Math.floor(f), j = Math.min(i + 1, n - 1), u = f - i, F = r.frames, { S } = units();
  const a = new THREE.Quaternion(F[i * 7 + 3], F[i * 7 + 4], F[i * 7 + 5], F[i * 7 + 6]), b = new THREE.Quaternion(F[j * 7 + 3], F[j * 7 + 4], F[j * 7 + 5], F[j * 7 + 6]);
  return { x: lerp(F[i * 7], F[j * 7], u) * S, y: lerp(F[i * 7 + 1], F[j * 7 + 1], u) * S, z: lerp(F[i * 7 + 2], F[j * 7 + 2], u) * S, q: a.slerp(b, u), i };
}
function show(b, inset) { b.full.visible = !inset || !b.inset; if (b.inset) b.inset.visible = !!inset; return inset && b.inset ? b.inset : b.full; }
// does the piece (center sx, sy screen px; turned ang clockwise) overlap the logo's frame walls?
function overFrame(p, sx, sy, ang) {
  const g = frameGeo; if (!g) return false;
  if (p._ptsR !== R) { p._pts = outlinePoints(p); p._ptsR = R; }
  const pts = p._pts, c = Math.cos(ang), s = Math.sin(ang);
  for (const q of pts) { // a corner of the piece in a wall
    const x = sx + q.x * c - q.y * s, y = sy + q.x * s + q.y * c;
    if (inPolyPts(g.outer, x, y) && !inPolyPts(g.inner, x, y)) return true;
    const d = Math.hypot(x - g.cc.x, y - g.cc.y); if (d > g.rIn && d < g.rOut) return true;
  }
  for (const w of g.line) { // a wall running under the piece
    const dx = w.x - sx, dy = w.y - sy; if (inPolyPts(pts, dx * c + dy * s, -dx * s + dy * c)) return true;
  }
  return false;
}
function place(b, m, x, y, z, q) { [b.full, b.inset].forEach(o => { if (o) { o.position.set(x, y, z); o.quaternion.copy(q); } }); }
const zq = ang => new THREE.Quaternion().setFromAxisAngle(new THREE.Vector3(0, 0, 1), -ang); // page angle (clockwise) → world turn
function draw() { renderer.domElement.style.transform = canvas.style.transform; renderer.render(scene, camera); }

window.addEventListener('resize', () => { if (built) { ensure(); prepare(); } });

window.Scene3D = {
  ok: false,
  edge,
  // the explosion click: throw the pieces (worked out ahead of time if possible). false = couldn't (then: the scripted flight)
  start() {
    ensure();
    plan = ready && ready.key === sizeKey() ? ready : makePlan(); ready = null; blend = null;
    if (!plan) return false;
    pieces.forEach(p => {
      const r = plan[p.id];
      let a = -r.yaw; a = Math.atan2(Math.sin(a), Math.cos(a)); // where it ends up is its scattered spot; its resting turn is its start angle
      p._hit = 0; p._roll = 0; p._knock = 0; p.delay = r.delay * 1000; p.target = r.end; p.startAngle = a; p.startDist = Math.max(Math.hypot(r.end.x - p.slot.x, r.end.y - p.slot.y), 1e-3);
      p.flightMs = (r.restAt >= 0 ? r.restAt : r.frames.length / 7 - 1) * FRAME_MS; p.hitMs = r.firstHit >= 0 ? r.firstHit * FRAME_MS : null;
    });
    return true;
  },
  planInfo() { return plan && { ms: plan.ms, fallbacks: plan.fallbacks, why }; },
  // the throw, `el` ms after the click. Updates each piece's pos/angle for the page. true when they've all stopped
  flight(el, look) {
    if (!plan) return true;
    ensure(); paint(look);
    const { T } = units(); let done = true;
    pieces.forEach(p => {
      const r = plan[p.id], tm = el - (p.delay || 0), b = blocks[p.id], f = frameAt(r, tm);
      if (tm < p.flightMs + 60) done = false;
      const m = show(b, tm <= 0); // still in the logo (cracks showing) until it leaves
      const dep = pocketD(T); if (dep && tm < 80) f.z -= dep * (1 - Math.max(tm, 0) / 80); // starts down in the pocket
      place(b, m, f.x, f.y, f.z, f.q);
      p.pos = toLogo(f.x, -f.y);
      const ax = new THREE.Vector3(1, 0, 0).applyQuaternion(f.q); p.angle = -Math.atan2(ax.y, ax.x);
      p.air = Math.max(f.z - T / 2, 0) / T;
      p.explodeE = Math.min(Math.max(tm / Math.max(p.flightMs, 1), 0), 1);
      setAlpha(b, Math.min(Math.max(1 + (ruleOpacity(p) - 1) * p.explodeE, 0), 1));
      if (p.hitMs != null && tm >= p.hitMs && !p.landed) { p.landed = true; shakeScreen(CONFIG.shakeLandPx, CONFIG.shakeLandMs); }
      p.presses = tm >= 0 ? r.presses[Math.min(f.i, r.presses.length - 1)] : null;
      while (tm >= 0 && p._hit < r.hits.length && r.hits[p._hit][0] <= f.i) { const h = r.hits[p._hit++]; window.groundHit?.(h[1], h[2], h[3], h[0] * FRAME_MS + (p.delay || 0), footprint(p, r, h[0], h[3], h[5])); window.clatterHit?.(h[4], h[3], h[1]); } // impact rings, and the clatter sound
      while (tm >= 0 && (p._roll || 0) < r.rolls.length && r.rolls[p._roll || 0][0] <= f.i) { const rl = r.rolls[p._roll = (p._roll || 0)]; p._roll++; window.clatterHit?.(1, rl[1], 0, CONFIG.rollVolume); } // tipping over an edge: an Edge clatter, quieter
      while (tm >= 0 && p._knock < r.knocks.length && r.knocks[p._knock][0] <= f.i) { const k = r.knocks[p._knock++]; window.clatterHit?.(CONFIG.knockContact, k[1], 0, CONFIG.knockVolume); } // knocked into another piece
      window.scrapeAt?.(p.id, tm >= 0 && tm < p.flightMs ? r.slide[Math.min(f.i, r.slide.length - 1)] || 0 : 0); // the slide sound
    });
    logoGroup.scale.set(1, 1, 1); logoGroup.position.set(0, 0, 0); ghostRoot.visible = false;
    draw();
    return done;
  },
  // after the throw: ease from where physics left each block into its resting pose (no jump)
  endFlight(now) { blend = { start: now, from: blocks.map(b => { const m = b.full; return { p: m.position.clone(), q: m.quaternion.clone() }; }) }; plan = null; },
  // every other moment: the page says where each piece is (items: {p, s, a, ang, held}), and the 3D follows
  render({ items, look, now, logoScale = 1, flat = false }) {
    ensure(); paint(look);
    const { T } = units(), byId = new Map((items || []).map(it => [it.p.id, it]));
    const k = blend ? Math.min((now - blend.start) / CONFIG.swap3dMs, 1) : 1, ke = 1 - Math.pow(1 - k, 3);
    pieces.forEach(p => {
      const i = p.id, b = blocks[i], it = byId.get(p.id);
      let x, y, z = T / 2, q, a = 1, inset;
      if (it) {
        x = it.s.x; y = -it.s.y; q = zq(it.ang); a = it.a;
        const dt = b.t ? Math.min(now - b.t, 100) : 16; b.t = now;
        if (flat) { z += (p.air || 0) * CONFIG.flyHeight * T; b.h = 0; b.vh = 0; } // the scripted flight
        else { // held up; anything over the frame rides on top of its walls; in its slot, it sinks into the pocket; let go, it drops and bounces
          const dep = pocketD(T), inPocket = dep > 0 && (phase === 'intro' || phase === 'snapping' || p.clicked);
          const want = dep ? 0 : overFrame(p, it.s.x, it.s.y, it.ang) ? 1 : 0;
          b.over = (b.over || 0) + (want - (b.over || 0)) * (1 - Math.exp(-dt / CONFIG.overFrameMs));
          const target = inPocket ? -dep : Math.max(it.held ? (p.lift || 0) * CONFIG.liftHeight * T : 0, b.over * (CONFIG.logoWallHeight * T + 1));
          b.h = b.h || 0; b.vh = b.vh || 0;
          if (phase === 'intro') { b.h = target; b.vh = 0; }
          else if (target >= b.h) { b.vh = 0; b.h = b.h < 0 ? b.h + (target - b.h) * (1 - Math.exp(-dt / 40)) : target; if (target - b.h < 0.05) b.h = target; } // pulled out of the pocket: eases up
          else {
            const g = CONFIG.dropGravity * T / 1e6; // block-thicknesses/s² → px/ms²
            b.vh -= g * dt; b.h += b.vh * dt;
            if (b.h <= target) { b.h = target; b.vh = -b.vh * CONFIG.dropBounce; if (b.vh * b.vh < 2 * g * 0.02 * T) b.vh = 0; }
          }
          z += b.h;
          // tips toward where it's being dragged (its bottom lags), wobbles back flat when let go or stopped
          const max = CONFIG.tilt3dMaxDeg, on = it.held && !p.clicked && p.sv;
          let tx = on ? p.sv.x / 1000 * CONFIG.tilt3dDegPer1000 : 0, ty = on ? p.sv.y / 1000 * CONFIG.tilt3dDegPer1000 : 0;
          const tm = Math.hypot(tx, ty); if (tm > max) { tx *= max / tm; ty *= max / tm; }
          b.tx = b.tx || 0; b.ty = b.ty || 0; b.tvx = b.tvx || 0; b.tvy = b.tvy || 0;
          const w = 2 * Math.PI * CONFIG.tiltSpringHz / 1000, zz = CONFIG.tiltSpringDamping; let rem = dt;
          while (rem > 0) { const h = Math.min(rem, 4); b.tvx += (-w * w * (b.tx - tx) - 2 * zz * w * b.tvx) * h; b.tvy += (-w * w * (b.ty - ty) - 2 * zz * w * b.tvy) * h; b.tx += b.tvx * h; b.ty += b.tvy * h; rem -= h; }
          const deg = Math.hypot(b.tx, b.ty);
          if (deg > 0.01) { const wx = b.tx / deg, wy = -b.ty / deg; q = new THREE.Quaternion().setFromAxisAngle(new THREE.Vector3(-wy, wx, 0), deg * Math.PI / 180).multiply(q); }
        }
        inset = phase === 'intro' || ((phase === 'play' || phase === 'snapping') && p.clicked && !(phase === 'snapping' && (p.gapE || 0) >= 0.5));
      } else { // done: the whole logo, no cracks; it hops a little as it stitches together
        const s = toScreen(p.slot); x = s.x; y = -s.y; q = zq(0); inset = false; z -= pocketD(T);
        const ht = typeof settleStart === 'number' ? (now - settleStart) / CONFIG.stitchHopMs : 9;
        if (ht >= 0 && ht < 2) z += CONFIG.stitchHopT * T * (ht < 1 ? Math.sin(Math.PI * ht) : 0.3 * Math.sin(Math.PI * (ht - 1)));
      }
      if (k < 1) { const f = blend.from[i], P = new THREE.Vector3(x, y, z).lerp(f.p, 1 - ke); x = P.x; y = P.y; z = P.z; q = f.q.clone().slerp(q, ke); }
      const m = show(b, inset); place(b, m, x, y, z, q); setAlpha(b, a);
      const rimOn = !!it && !(phase === 'snapping' && !inset); // not on the whole logo (it would draw its seams)
      [b.full, b.inset].forEach(o => { if (o) o.children[0].visible = rimOn; });
    });
    if (k >= 1) blend = null;
    // the finished logo pulses: blocks and frame together, round the logo's center
    logoGroup.scale.set(logoScale, logoScale, 1); logoGroup.position.set(C.x * (1 - logoScale), -C.y * (1 - logoScale), 0);
    syncGhosts(now, look, logoScale);
    draw();
  },
  reset() { plan = null; blend = null; prepare(); },
  _sim: (p, vh) => simulate(p, { vh }), // for testing
  _debug: () => ({ blocks, camera, THREE, simulate, makePlan }),
};
try { build(); window.Scene3D.ok = true; prepare(); } catch (err) { console.warn('3D unavailable, using the flat pieces', err); if (renderer) renderer.domElement.style.display = 'none'; }
