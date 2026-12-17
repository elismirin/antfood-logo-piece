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
let circleFillMesh = null; const water = { bubbles: [], pops: [], last: 0, spawn: 0 }; // the circle filling up at the end (2026-12-08, Eli)
let riseWallMesh = null, riseWallH = 0, riseWallT = 0; // the wall that rises round the logo at the end (2026-12-08, Eli)
let rimMat, pocketWalls = [], wallKey = '', sky, footMat, floorTint, structShadow, pocketSide, renderer, scene, root, ghostRoot, camera, light, groundShadow, logoGroup, structMats, built = null;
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
function outlinePoints(p, step = 0.06) {
  const pts = [], r = CIRCLE.r * R;
  for (const q of p.outline) {
    if (q.arc) {
      const hx = p.hole.x * R, hy = p.hole.y * R;
      let sweep = q.a2 - q.a1;
      if (q.ccw) { while (sweep > 0) sweep -= 2 * Math.PI; } else { while (sweep < 0) sweep += 2 * Math.PI; }
      const n = Math.max(step > 0.1 ? 2 : 6, Math.ceil(Math.abs(sweep) / step));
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
function insetPoints(p, hw, widthAt) { // widthAt(x, y) (logo units): a crack's half-width there, instead of hw everywhere
  const pts = outlinePoints(p).filter((q, i, A) => { const o = A[(i - 1 + A.length) % A.length]; return Math.hypot(q.x - o.x, q.y - o.y) > 0.5; }), n = pts.length, d = [], nrm = []; // (no near-duplicate corners: where an arc meets a cut there were two a hair apart, and the tiny edge between threw the corner off)
  for (let i = 0; i < n; i++) {
    const a = pts[i], b = pts[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy) || 1;
    const cut = onCut(a.x / R + p.slot.x, a.y / R + p.slot.y) && onCut(b.x / R + p.slot.x, b.y / R + p.slot.y)
      && onCut((a.x + b.x) / 2 / R + p.slot.x, (a.y + b.y) / 2 / R + p.slot.y); // (and its middle: a side running from one crack's end straight to the next crack's end is the logo's edge, not a crack)
    let nx = -dy / L, ny = dx / L; const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
    if (!inPolyPts(pts, mx + nx * 0.5, my + ny * 0.5)) { nx = -nx; ny = -ny; } // point inward
    d.push(cut ? (widthAt ? widthAt(mx / R + p.slot.x, my / R + p.slot.y) : hw) : 0); nrm.push({ x: nx, y: ny });
  }
  const out = pts.map((v, i) => {
    const j = (i - 1 + n) % n; if (!d[i] && !d[j]) return v;
    const a1 = { x: pts[j].x + nrm[j].x * d[j], y: pts[j].y + nrm[j].y * d[j] }, u1 = { x: v.x - pts[j].x, y: v.y - pts[j].y };
    const a2 = { x: v.x + nrm[i].x * d[i], y: v.y + nrm[i].y * d[i] }, u2 = { x: pts[(i + 1) % n].x - v.x, y: pts[(i + 1) % n].y - v.y };
    const hx = p.hole.x * R, hy = p.hole.y * R, hr = CIRCLE.r * R;
    if (Math.abs(Math.hypot(v.x - hx, v.y - hy) - hr) < 0.5 && (d[i] ? !d[j] : !d[i])) { // a crack meeting the circle: the corner goes where the pulled-in cut edge meets the circle itself
      const o = d[j] ? a1 : a2, u = d[j] ? u1 : u2, L = Math.hypot(u.x, u.y) || 1, ux = u.x / L, uy = u.y / L; // (a straight edge's line ran past it: a sliver poked into the circle, its side showing)
      const fx = o.x - hx, fy = o.y - hy, B = fx * ux + fy * uy, Cc = fx * fx + fy * fy - hr * hr, D = B * B - Cc;
      if (D >= 0) { const r1 = -B - Math.sqrt(D), r2 = -B + Math.sqrt(D), c1 = { x: o.x + ux * r1, y: o.y + uy * r1 }, c2 = { x: o.x + ux * r2, y: o.y + uy * r2 };
        return Math.hypot(c1.x - v.x, c1.y - v.y) < Math.hypot(c2.x - v.x, c2.y - v.y) ? c1 : c2; }
    }
    const cr = u1.x * u2.y - u1.y * u2.x;
    if (Math.abs(cr) > 1e-6 * Math.hypot(u1.x, u1.y) * Math.hypot(u2.x, u2.y)) {
      const t = ((a2.x - a1.x) * u2.y - (a2.y - a1.y) * u2.x) / cr, q = { x: a1.x + u1.x * t, y: a1.y + u1.y * t };
      if (Math.hypot(q.x - v.x, q.y - v.y) < 4 * Math.max(d[i], d[j])) return q;
    }
    const k = d[i] ? i : j; return { x: v.x + nrm[k].x * d[k], y: v.y + nrm[k].y * d[k] };
  });
  return untangle(roughen(out, d, nrm, p));
}
// an outline that crosses itself (it can fold over where a crack meets the edge at a sharp angle): the little loop is cut off at the crossing.
// Left in, the filled shape drew a stray dark sliver across the see-through piece (2026-12-05, Eli)
function untangle(P) {
  const cr = (o, a, b) => (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x);
  for (let guard = 0; guard < 50; guard++) {
    const n = P.length; let hit = null;
    for (let i = 0; i < n && !hit; i++) for (let j = i + 2; j < n; j++) {
      if (i === 0 && j === n - 1) continue;
      const a = P[i], b = P[i + 1], c = P[j], d = P[(j + 1) % n], d1 = cr(a, b, c), d2 = cr(a, b, d), d3 = cr(c, d, a), d4 = cr(c, d, b);
      if (d1 * d2 < 0 && d3 * d4 < 0) { const t = d3 / (d3 - d4); hit = { i, j, x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t }; break; }
    }
    if (!hit) return P;
    const { i, j } = hit, x = { x: hit.x, y: hit.y };
    P = j - i <= n / 2 ? [...P.slice(0, i + 1), x, ...P.slice(j + 1)] // drop the shorter way round between the two crossing edges
                       : [x, ...P.slice(i + 1, j + 1)];
  }
  return P;
}
// the crack edges as in Eli's reference photo (2026-12-05): a little uneven along their length, and the pieces' corners
// worn round where a crack meets the logo's edge or the circle, so each crack opens into a small notch there
function crackHash(x, y) { const h = Math.sin(x * 127.1 + y * 311.7) * 43758.5453; return h - Math.floor(h); } // 0..1, the same for the same spot
function roughen(out, d, nrm, p) {
  const n = out.length; if (!(CONFIG.crackJag > 0) && !(CONFIG.crackChip > 0)) return out;
  // 1) uneven: each crack edge split into short steps, each pulled in a random (but fixed) amount: never out, so the gap never closes
  const pts = [], isCut = [], corner = [];
  for (let i = 0; i < n; i++) {
    const a = out[i], b = out[(i + 1) % n], j = (i - 1 + n) % n;
    pts.push(a); isCut.push(!!d[i]); corner.push(!!d[i] !== !!d[j] ? Math.max(d[i], d[j]) : 0); // a crack's end: one side a crack, the other the logo's edge or the circle
    if (!d[i] || !(CONFIG.crackJag > 0)) continue;
    const L = Math.hypot(b.x - a.x, b.y - a.y), step = Math.max(CONFIG.crackJagStep * d[i], 1), m = Math.floor(L / step);
    for (let k = 1; k < m; k++) {
      const t = k / m, x = a.x + (b.x - a.x) * t, y = a.y + (b.y - a.y) * t, lx = x / R + p.slot.x, ly = y / R + p.slot.y;
      const off = d[i] * CONFIG.crackJag * crackHash(lx * 50, ly * 50);
      pts.push({ x: x + nrm[i].x * off, y: y + nrm[i].y * off }); isCut.push(true); corner.push(0);
    }
  }
  if (!(CONFIG.crackChip > 0)) return pts;
  // 2) worn corners: at each crack's end, cut the corner off along a curve, a little bigger or smaller at each one
  const N = pts.length, drop = new Array(N).fill(false), add = {};
  const walk = (i, dir, dist) => { let k = i, left = dist; for (let s = 0; s < N; s++) { const nk = (k + dir + N) % N, L = Math.hypot(pts[nk].x - pts[k].x, pts[nk].y - pts[k].y); if (L >= left) { const t = left / L; return { at: k, pt: { x: pts[k].x + (pts[nk].x - pts[k].x) * t, y: pts[k].y + (pts[nk].y - pts[k].y) * t } }; } left -= L; k = nk; if (k !== i) drop[k] = true; } return null; };
  for (let i = 0; i < N; i++) {
    if (!corner[i]) continue;
    if (!CONFIG.chipOuterEdge && Math.abs(Math.hypot(pts[i].x - p.hole.x * R, pts[i].y - p.hole.y * R) - CIRCLE.r * R) > 1) continue; // where a crack meets the logo's outer edge: no chip, so the side along the indent's wall stays fully flat (2026-12-05, Eli)
    const v = pts[i], lx = v.x / R + p.slot.x, ly = v.y / R + p.slot.y, c = corner[i] * 2 * CONFIG.crackChip * (0.7 + 0.6 * crackHash(lx * 31, ly * 17));
    const A = walk(i, -1, c), B = walk(i, 1, c); if (!A || !B) continue;
    drop[i] = true; const curve = [];
    for (let k = 0; k <= 6; k++) { const t = k / 6, u = 1 - t; curve.push({ x: u * u * A.pt.x + 2 * u * t * v.x + t * t * B.pt.x, y: u * u * A.pt.y + 2 * u * t * v.y + t * t * B.pt.y }); }
    add[i] = curve;
  }
  const res = []; for (let i = 0; i < N; i++) { if (add[i]) res.push(...add[i]); else if (!drop[i]) res.push(pts[i]); }
  return res;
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
  const real = CONFIG.throwRealShape !== false, body = new CANNON.Body({ mass: 0.3, material: blockMat, ...(real ? {} : { shape }), linearDamping: 0.02, angularDamping: 0.06, collisionFilterGroup: 16 }); // group 16: the thrown piece
  if (real) freshShape(p).forEach(sh => body.addShape(sh.shape, sh.offset)); // (2026-12-14, Eli: its real shape, in convex chunks: the hull filled in its notches, so a corner could land on, or catch on, nothing and buzz)
  // the pieces already worked out (group 8), knocking into this one: each only once the two have come apart (they start packed together in the logo)
  world.addContactMaterial(new CANNON.ContactMaterial(blockMat, blockMat, { friction: CONFIG.knockFriction, restitution: CONFIG.knockBounce }));
  const myDelay = tries.delay || 0;
  const obs = (tries.others || []).map(o => { const k = new CANNON.Body({ mass: 0, type: CANNON.Body.KINEMATIC, material: blockMat, ...(o.parts ? {} : { shape: o.shape }), collisionFilterGroup: 8, collisionFilterMask: 16 }); if (o.parts) o.parts.forEach(sh => k.addShape(sh.shape, sh.offset)); world.addBody(k); k.collisionResponse = false; return { k, o, lead: (myDelay - o.delay) / STEP, end: o.frames.length / 7 * REC, armed: false }; });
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
  const frames = [], presses = [], hits = [], slide = [], rolls = []; let lastRoll = -99, rolling = false, touchRun = 0, touchMax = 0, restHit = false; let groundOn = !groundAt; let firstHit = -1, restAt = -1, lastHit = -99, knocks = [], lastKnock = -99, sleepFrom = -1; // knocks: [frame, speed] it struck another piece; // rolls: [frame, speed] a piece tipping over one of its edges while touching the ground (not a strike). hits: [frame, x, y, speed, contact, thud] where it struck the ground. contact: 0 face, 1 edge, 2 corner (for the clatter sound); thud: 1 for the final thud onto its face. slide: how fast it's sliding along the ground (m/s), each recorded frame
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
      if (world.contacts.some(eq => (eq.bi === body || eq.bj === body) && eq.enabled && (eq.bi.collisionFilterGroup === 8 || eq.bj.collisionFilterGroup === 8))) touchMax = Math.max(touchMax, ++touchRun); else touchRun = 0;
      for (const eq of world.contacts) { if (!eq.enabled || (eq.bi !== body && eq.bj !== body)) continue; const o = eq.bi === body ? eq.bj : eq.bi; if (o.collisionFilterGroup === 8 && o.collisionResponse && Math.hypot(o.velocity.x, o.velocity.y, o.velocity.z) + Math.hypot(o.angularVelocity.x, o.angularVelocity.y) * 0.1 < (CONFIG.knockRestingSpeed ?? 0.25)) restHit = true; } // touched a piece lying still: that piece can't react (each throw is worked out one piece at a time), so it would look like it glitches through //how long it stays against another piece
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
  return { frames, presses, hits, slide, rolls, knocks, shape, parts: real ? freshShape(p) : null, touchMax, restHit, delay: myDelay, firstHit, restAt, thud: thud < 0 ? -1 : Math.floor(thud / REC), flat: up.z > 0.995, end, yaw: Math.atan2(ax.y, ax.x), travel: Math.hypot(end.x - p.slot.x, end.y - p.slot.y) };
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
  if (r.touchMax > (CONFIG.knockMaxTouchFrames ?? 10)) return no('leaning on another piece');
  if (r.restHit) return no('hit a piece lying still'); // (2026-12-14, Eli: a quick knock is fine; staying against another piece is where the buzzing came from)
  return true;
}
const sizeKey = () => [W, H, R].join('x');
// working out the throw, one simulated throw at a time: yields how far along it is (0..1) after each, returns the plan
function* planSteps() {
  const t0 = performance.now(), out = [], placed = []; let fallbacks = 0, pi = 0;
  for (const p of pieces) {
    const s = toScreen(p.slot), ang = Math.atan2(-p.slot.y, p.slot.x), ux = Math.cos(ang), uy = -Math.sin(ang), e = edge();
    const tx = ux > 0 ? (W - e - s.x) / ux : ux < 0 ? (e - s.x) / ux : Infinity, ty = uy > 0 ? (H - e - s.y) / uy : uy < 0 ? (e - s.y) / uy : Infinity;
    const far = Math.min(tx, ty) / R, want = CONFIG.minSlotDistInRadii + (far - CONFIG.minSlotDistInRadii) * (0.25 + Math.random() * 0.5);
    let vh = CONFIG.phys3dOut, best = null, firstFlat = null; const delay = Math.random() * (CONFIG.explodeStaggerMs || 0) / 1000; // when it leaves (s after the click)
    for (let k = 0; k < CONFIG.phys3dTries; k++) {
      const r = simulate(p, { vh, delay, others: placed });
      yield (pi + (k + 1) / CONFIG.phys3dTries) / pieces.length;
      if (okSpot(p, r, placed)) { best = r; break; }
      if (r.flat && r.restAt >= 0 && !(r.touchMax > (CONFIG.knockMaxTouchFrames ?? 10)) && !r.restHit && (!firstFlat || Math.abs(Math.sin(r.yaw / 2)) > Math.abs(Math.sin(firstFlat.yaw / 2)))) { const q = toScreen(r.end), e = edge(); if ((CONFIG.screenWall ? (q.x > e && q.x < W - e && q.y > e && q.y < H - e) : onScreen(p, q, -r.yaw)) && offLogo(p, q, -r.yaw)) firstFlat = r; } // fallback: the most-turned one that's flat, on screen and off the logo
      if (r.restAt >= 0 && !CONFIG.edgeBounce) vh *= Math.min( // (bouncing off the edges: always full power)
        Math.max(want / Math.max(r.travel, 0.2), 0.7), 1.4);
    }
    if (!best) { best = firstFlat; fallbacks++; }
    if (!best) return null;
    best.bound = p.bound; placed.push(best); out[p.id] = best; pi++;
    yield pi / pieces.length;
  }
  out.ms = performance.now() - t0; out.fallbacks = fallbacks; out.key = sizeKey();
  return out;
}
function makePlan() { const g = planSteps(); let r; do r = g.next(); while (!r.done); return r.value; } // all at once (when there's no plan ready at the click)
// work the throw out ahead of time (while the logo just sits there), so the click doesn't stall. It works in short slices
// (about 10 ms each), letting the page draw between them, so the loading logo keeps filling instead of freezing while it works
// (2026-12-06, Eli: "the loading, always pauses at a certain point")
let planJob = null, planFrac = 0;
function prepare() {
  clearTimeout(prepTimer); planJob = null; planFrac = 0;
  prepTimer = setTimeout(() => {
    if (!(phase === 'intro' || phase === 'done')) return;
    const g = planSteps(), job = planJob = {};
    const slice = () => {
      if (planJob !== job) return; // started over (a resize) or no longer wanted (the click came first)
      const t = performance.now();
      for (;;) {
        const r = g.next();
        if (r.done) { planJob = null; planFrac = 1; ready = r.value; return; }
        planFrac = r.value; if (performance.now() - t > 10) break;
      }
      setTimeout(slice, 0);
    };
    slice();
  }, 400);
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
    rimMat = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false, side: THREE.DoubleSide }); // the bright lip along the pocket's edges
    footMat = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false, side: THREE.DoubleSide });
    pocketSide = new THREE.MeshBasicMaterial({ vertexColors: true, shadowSide: THREE.BackSide, transparent: true }); // transparent: drawn after the ground's see-through top, so the top hides any wall that would show through it (the bottom corners did) // shaded by hand (see shadeWalls): bright facing the light, dark facing away groundShadow.material.shadowSide = THREE.BackSide; // the slab casts from its underside (no speckle on its top)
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
  light.shadow.mapSize.set(window.shadowMapSize || 2048, window.shadowMapSize || 2048); light.shadow.bias = -0.00012; light.shadow.normalBias = CONFIG.shadowNormalBias ?? 0.8; // normalBias: no streaks along curved walls (the circle's) // small, so a wall's shadow starts right at its base (a bigger one left a light line between them)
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
    pocketWalls = [slab.geometry, island.geometry]; wallKey = '';
    [slab, island].forEach(m => { m.position.z = -dep; m.castShadow = m.receiveShadow = true; m.renderOrder = -10; logoGroup.add(m); });
    floor.position.z = -dep + 0.05; floor.receiveShadow = true; floor.renderOrder = -9.6; logoGroup.add(floor); // after the ground's top: hidden under it (drawn first, it showed its shadows through the see-through top: a gray crescent on the circle)
    const tint = new THREE.Mesh(floor.geometry.clone(), floorTint); tint.position.z = -dep + 0.02; tint.renderOrder = -9.7; logoGroup.add(tint); // the floor: a touch different (it gets less sky)
    logoGroup.add(footShade(TRAP.map(abs), 1, -dep + 0.1), footShade(circlePts(cc.x, cc.y, cr), -1, -dep + 0.1));
    logoGroup.add(rimLight(TRAP.map(abs), 1, 0.1), rimLight(circlePts(cc.x, cc.y, cr), -1, 0.1));
    groundShadow.visible = false; // the slab's top is the ground now
  }
  // the ending: a wall out of the ground round the logo, wider than its outline (the pieces drift out past it), rising toward the pieces as the chord nears
  // (2026-12-08, Eli: "what if the ground, like a wall out of the ground, kind of rises up to meet the pieces ... maybe like a wider outline, but like a wall").
  // Built 1 px tall and stretched; its top shows the ground through it, with the shadows on it, and its sides are shaded like the pocket's walls
  { const gap = CONFIG.riseWallGap * R, w = CONFIG.riseWallWidth * R;
    riseWallMesh = new THREE.Mesh(shadeWalls(extrude(trapOut(gap + w), 1, [trapOut(gap)])), [groundShadow.material, pocketSide]);
    riseWallMesh.castShadow = riseWallMesh.receiveShadow = true; riseWallMesh.visible = false; riseWallMesh.renderOrder = -10; riseWallH = 0;
    if (CONFIG.riseWall) logoGroup.add(riseWallMesh); else { riseWallMesh.geometry.dispose(); riseWallMesh = null; }
    pocketWalls.push(...(riseWallMesh ? [riseWallMesh.geometry] : [])); }
  // the ending: the circle filling from the bottom up (see circleFill): a flat shape on the circle's ground, rebuilt as it fills
  // (watery: 2026-12-08, Eli: "give the circle filling up some more texture, give it like watery texture and ripples and waves on top, maybe some bubbles?"): drawn each frame on
  // a 2D canvas mapped onto a square over the circle
  { const cc = abs(CIRCLE.c), cr = CIRCLE.r * R;
    if (!water.cv) { water.cv = document.createElement('canvas'); water.cv.width = water.cv.height = 512; water.tex = new THREE.CanvasTexture(water.cv); water.tex.colorSpace = THREE.SRGBColorSpace; }
    circleFillMesh = new THREE.Mesh(new THREE.PlaneGeometry(2 * cr, 2 * cr), new THREE.MeshBasicMaterial({ map: water.tex, transparent: true, depthWrite: false }));
    circleFillMesh.position.set(cc.x, -cc.y, 0.15); circleFillMesh.renderOrder = -9; circleFillMesh.visible = false; logoGroup.add(circleFillMesh); }
  // the blocks: the whole piece, and the piece with cracks along its cuts (on the whole logo and when clicked in)
  const hw = scaled(CONFIG.introGap3dPx ?? CONFIG.introGapPx) / 2 * R;
  blocks = []; crackShown = -1; pieces.forEach(p => { blocks[p.id] = (() => {
    const top = new THREE.MeshBasicMaterial({ transparent: true, shadowSide: THREE.FrontSide }), side = new THREE.MeshLambertMaterial({ transparent: true, shadowSide: THREE.FrontSide }); // cast from the lit side: its underside sits right on the ground, so it'd leave the ground under it unshaded
    const alpha = new THREE.DataTexture(new Uint8Array([255, 255, 255, 255]), 1, 1); alpha.needsUpdate = true;
    const depth = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking, alphaHash: true, alphaMap: alpha }); // faint blocks cast faint shadows
    const rim = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, depthWrite: false }), shade = new THREE.ShadowMaterial({ transparent: true, depthWrite: false });
    const mk = pts => { const g = extrude(pts, T); g.translate(0, 0, -T / 2); const m = new THREE.Mesh(g, [top, side]); m.castShadow = true; m.receiveShadow = true; m.customDepthMaterial = depth; m.add(new THREE.Mesh(rimGeo(pts, T), rim)); m.add(topShadow(pts, [], T / 2, shade)); logoGroup.add(m); m.userData.pts = pts; return m; }; // children: [rim, shadow layer]
    const full = mk(outlinePoints(p)), worn = (() => { try { const g = extrude(insetPoints(p, Math.max(hw, 0.5)), T); g.translate(0, 0, -T / 2); return g; } catch (e) { return full.geometry; } })(); // (if the chipped shape can't be made at this size, its ghosts use the plain block rather than the 3D failing altogether) // (worn: the piece's own chipped shape, for its ghosts: 2026-12-06, Eli)
    return { full, worn, wornEdges: new THREE.EdgesGeometry(worn, 25), inset: hw > 0 ? mk(insetPoints(p, hw)) : null, top, side, alpha, rim, shade, edges: new THREE.EdgesGeometry(full.geometry, 25), outerEdges: outerOnly(new THREE.EdgesGeometry(full.geometry, 25), p), a: 1 };
  })(); }); // by piece id: picking a piece up moves it to the end of the list
  // for "is this block over the frame?": the frame's band, and points along the middle of its walls
  const lw = wallW(), mid = trapOut(lw / 2), line = [];
  mid.forEach((a, i) => { const b = mid[(i + 1) % mid.length], n = Math.ceil(Math.hypot(b.x - a.x, b.y - a.y) / 5); for (let k = 0; k < n; k++) line.push({ x: a.x + (b.x - a.x) * k / n, y: a.y + (b.y - a.y) * k / n }); });
  line.push(...circlePts(cc.x, cc.y, cr - lw / 2, 120));
  frameGeo = { outer: trapOut(lw - 1), inner: trapOut(1), cc, rIn: cr - lw + 1, rOut: cr - 1, line };
  built = { W, H, R, dpr };
}
// the cracks forming (2026-12-04, Eli: "emanate out from the center circle, so they get wider as they spread toward th outer edge"):
// each crack starts at the circle and runs out to the logo's edge as k goes 0 → 1, narrow at the circle and full width at the edge
function crackWidth(hw, k) {
  const c = CIRCLE.c, r = CIRCLE.r, front = 1 - Math.pow(1 - k, 2), tip = CONFIG.crackTipLength;
  const ends = CUTS.map(cu => Math.max(...[cu[0], cu[cu.length - 1]].map(q => Math.hypot(q.x - c.x, q.y - c.y)))); // each crack's far end (at the logo's edge)
  return (x, y) => {
    let ci = 0, best = Infinity; CUTS.forEach((cu, i) => { for (let j = 0; j + 1 < cu.length; j++) { const d = segDist(x, y, cu[j], cu[j + 1]); if (d < best) { best = d; ci = i; } } });
    const t = Math.min(Math.max((Math.hypot(x - c.x, y - c.y) - r) / Math.max(ends[ci] - r, 1e-3), 0), 1); // 0 at the circle, 1 at the edge
    const grown = Math.min(Math.max((front * (1 + tip) - t) / tip, 0), 1); // reached yet? (a short tapering tip at the front)
    return hw * (CONFIG.crackTaper + (1 - CONFIG.crackTaper) * t) * grown;
  };
}
// the cracked block's outline with its cut edges pulled in by hw: rebuilt as the cracks open
let crackShown = -1;
function setInset(b, p, hw, widthAt) {
  const { T } = units(), pts = insetPoints(p, hw, widthAt), m = b.inset;
  const g = extrude(pts, T); g.translate(0, 0, -T / 2); m.geometry.dispose(); m.geometry = g; m.userData.pts = pts;
  const rim = m.children[0]; rim.geometry.dispose(); rim.geometry = rimGeo(pts, T);
  const sh = m.children[1], sg = new THREE.ShapeGeometry(extrude(pts, null, [])); sg.translate(0, 0, T / 2 + 0.05); sh.geometry.dispose(); sh.geometry = sg;
}
// the block's edges without the ones along its cuts (for the whole-logo ghost: no seams)
function outerOnly(eg, p) {
  const a = eg.attributes.position.array, keep = [], cut = (x, y) => onCut(x / R + p.slot.x, -y / R + p.slot.y);
  for (let i = 0; i < a.length; i += 6) if (!(cut(a[i], a[i + 1]) && cut(a[i + 3], a[i + 4]) && cut((a[i] + a[i + 3]) / 2, (a[i + 1] + a[i + 4]) / 2))) keep.push(...a.slice(i, i + 6));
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
      const add = (p, x, y, whole) => { const b = blocks[p.id], m = new THREE.Mesh(whole ? b.full.geometry : b.worn, fill), l = new THREE.LineSegments(whole ? b.outerEdges : b.wornEdges, line); m.position.set(x, y, 0); l.position.set(x, y, 0); group.add(m, l); }; // a piece's ghost: its worn corners (2026-12-06, Eli: "Echos that come off of the pieces have sharp corners still")
      if (g.piece) add(g.piece, 0, 0); else pieces.forEach(p => { const s = toScreen(p.slot); add(p, s.x - C.x, -(s.y - C.y), true); });
      ghostRoot.add(group); o = { group, fill, line }; ghost3d.set(g, o);
    }
    const t = Math.min(Math.max((now - g.start) / CONFIG.ghostMs, 0), 1), size = CONFIG.ghostScaleSoft + (CONFIG.ghostScale - CONFIG.ghostScaleSoft) * g.strength;
    const grow = 1 + (size - 1) * ease(t), a = (g.light || !g.piece ? CONFIG.ghostOpacity : CONFIG.ghostFlatOpacity) * (1 - t);
    o.fill.color.copy(ink); o.line.color.copy(ink); o.fill.opacity = a * CONFIG.ghost3dFill; o.line.opacity = a * CONFIG.ghost3dLine;
    if (g.up && o.z0 === undefined) o.z0 = blocks[g.piece.id] ? blocks[g.piece.id].full.position.z : T / 2; // (rising at the end: from where the piece is up in the air)
    const z = (g.up ? o.z0 : T / 2 - (g.piece && !g.light ? 0 : pocketD(T))) + ease(t) * CONFIG.ghost3dRise * T;
    if (g.piece) { const s = toScreen(g.pos); o.group.position.set(s.x, -s.y, z); o.group.quaternion.copy(zq(g.angle)); o.group.scale.set(grow, grow, 1); }
    else { const k = grow * logoScale; o.group.position.set(C.x, -C.y, z); o.group.quaternion.identity(); o.group.scale.set(k, k, 1); }
  }
  ghostRoot.visible = true;
}
// faked light on the pocket's walls, by which way each faces: CONFIG.wallLit facing the light, CONFIG.wallDark facing away (times the ground color)
function shadeWalls(g, lit = CONFIG.wallLit, dark = CONFIG.wallDark) {
  const n = g.attributes.normal, col = new Float32Array(n.count * 3), [lx, ly] = CONFIG.blockLight, ll = Math.hypot(lx, ly), c = new THREE.Color();
  for (let i = 0; i < n.count; i++) {
    const nx = n.getX(i), ny = n.getY(i), h = Math.hypot(nx, ny);
    let v = 1;
    if (h > 0.5) { const d = (nx * lx / ll - ny * ly / ll) / h; v = dark + (lit - dark) * (d + 1) / 2; }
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
// the lip of the pocket catching the light: a thin bright line along the top of each wall, brightest where the wall faces the light,
// none where it faces away. Lies on the ground just outside the edge, fading out over pocketRimPx. dir: as footShade. Strength: the look's `rim`
function rimLight(pts, dir, z) {
  const P = v2(pts), n = P.length, w = CONFIG.pocketRimPx, pos = [], col = [], [lx, ly] = CONFIG.blockLight, ll = Math.hypot(lx, ly);
  const ccw = P.reduce((t, a, i) => { const b = P[(i + 1) % n]; return t + a.x * b.y - b.x * a.y; }, 0) > 0;
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy); if (L < 1e-6) continue;
    let nx = -dy / L, ny = dx / L; if (!ccw) { nx = -nx; ny = -ny; } nx *= dir; ny *= dir; // the wall's face: pointing into the pocket
    const k = Math.pow(Math.max(0, (nx * lx - ny * ly) / ll), CONFIG.rimFalloff); if (k < 0.01) continue; // facing the light: 1
    const q = (p, d) => [p.x - nx * d, p.y - ny * d]; // out onto the ground
    const [a0x, a0y] = q(a, -0.5), [b0x, b0y] = q(b, -0.5), [a1x, a1y] = q(a, w), [b1x, b1y] = q(b, w);
    pos.push(a0x, a0y, z, b0x, b0y, z, b1x, b1y, z, a0x, a0y, z, b1x, b1y, z, a1x, a1y, z);
    col.push(1, 1, 1, k, 1, 1, 1, k, 1, 1, 1, 0, 1, 1, 1, k, 1, 1, 1, 0, 1, 1, 1, 0);
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 4));
  const m = new THREE.Mesh(g, rimMat); m.renderOrder = -9; return m;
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
function ensure() {
  if (built && built.W === W && built.H === H && built.R === R && built.dpr !== dpr) { renderer.setPixelRatio(dpr); renderer.setSize(W, H); built.dpr = dpr; } // (only the sharpness changed, from the page's own quality step-down: no rebuild, 2026-12-17)
  if (!built || built.W !== W || built.H !== H || built.R !== R || built.dpr !== dpr) build();
  const sm = window.shadowMapSize || 2048; if (light && light.shadow.mapSize.x !== sm) { light.shadow.mapSize.set(sm, sm); light.shadow.map?.dispose(); light.shadow.map = null; } // (a smaller shadow picture on the lowest step)
}

// ---- colors for the look ----
// the circle's water at the end (see circleFill): a wavy surface rising from the bottom, lighter streaks under it, bubbles rising and popping at the top
function drawWater(g, look, now, drain = 0) {
  const cv = water.cv, c = cv.getContext('2d'), S = cv.width, r = S / 2, t = now / 1000, dt = Math.min((now - (water.last || now)) / 1000, 0.1); water.last = now;
  const ink = `rgb(${look.ink})`, bgc = (h => { h = (h || '#fff').replace('#', ''); if (h.length === 3) h = [...h].map(ch => ch + ch).join(''); return [0, 2, 4].map(i => parseInt(h.slice(i, i + 2), 16)).join(','); })(look.bg), hi = a => `rgba(${bgc},${a})`; // (the light in it: the ground's color)
  const A = S * (CONFIG.waterWave ?? 0.03) * (0.7 + 0.6 * g) * (1 + (CONFIG.waterDrainChop ?? 1.5) * drain), // (choppier as it drains)
    level = (S + 2 * A) * (1 - g) - A; // the surface: higher as it fills (full at 1, its waves above the top)
  const surf = x => level + A * (Math.sin(x / S * 9 + t * 2.6) * 0.6 + Math.sin(x / S * 17 - t * 3.7) * 0.3 + Math.sin(x / S * 4.3 + t * 1.3) * 0.5);
  c.clearRect(0, 0, S, S); c.save(); c.beginPath(); c.arc(r, r, r, 0, Math.PI * 2); c.clip();
  c.beginPath(); c.moveTo(0, S); for (let x = 0; x <= S; x += 4) c.lineTo(x, surf(x)); c.lineTo(S, S); c.closePath(); c.fillStyle = ink; c.fill(); // the water
  c.save(); c.clip();
  const gr = c.createLinearGradient(0, level - A, 0, level + S * 0.22); gr.addColorStop(0, hi(0.22)); gr.addColorStop(1, hi(0)); c.fillStyle = gr; c.fillRect(0, 0, S, S); // lighter just under the surface
  c.lineWidth = S * 0.006; // streaks of light drifting through it
  for (let k = 0; k < 7; k++) { const y0 = level + S * 0.06 + k * S * 0.11; if (y0 > S) break; c.strokeStyle = hi(0.07); c.beginPath();
    for (let x = 0; x <= S; x += 8) { const y = y0 + S * 0.012 * Math.sin(x / S * (6 + k) + t * (1.1 + 0.3 * k) + k); x ? c.lineTo(x, y) : c.moveTo(x, y); } c.stroke(); }
  water.spawn += dt * (CONFIG.waterBubbles ?? 7) * (0.4 + g); // bubbles: up from the bottom, wobbling, faster as they go
  while (water.spawn >= 1 && level < S * 0.97) { water.spawn--; const br = S * (0.012 + Math.random() * 0.03); water.bubbles.push({ x: r + (Math.random() - 0.5) * S * 0.75, y: S + br, r: br, v: S * (0.12 + Math.random() * 0.15), ph: Math.random() * 6 }); }
  water.bubbles = water.bubbles.filter(b => { b.v += S * 0.25 * dt; b.y -= b.v * dt; const x = b.x + Math.sin(t * 4 + b.ph) * S * 0.012;
    if (b.y - b.r <= surf(x)) { water.pops.push({ x, t: now, r: b.r }); return false; }
    c.lineWidth = Math.max(1.5, b.r * 0.22); c.strokeStyle = hi(0.55); c.beginPath(); c.arc(x, b.y, b.r, 0, Math.PI * 2); c.stroke();
    c.fillStyle = hi(0.12); c.fill(); c.fillStyle = hi(0.7); c.beginPath(); c.arc(x - b.r * 0.35, b.y - b.r * 0.35, b.r * 0.22, 0, Math.PI * 2); c.fill(); return true; });
  c.restore();
  c.lineWidth = S * 0.008; c.strokeStyle = hi(0.45); c.beginPath(); for (let x = 0; x <= S; x += 4) { const y = surf(x) + S * 0.006; x ? c.lineTo(x, y) : c.moveTo(x, y); } c.stroke(); // the bright line along the surface
  water.pops = water.pops.filter(p => { const u = (now - p.t) / 350; if (u >= 1) return false; // a bubble bursting at the top: a little ring opening out along the surface
    c.lineWidth = Math.max(1.5, p.r * 0.2); c.strokeStyle = `rgba(${look.ink},${0.8 * (1 - u)})`; c.beginPath(); c.ellipse(p.x, surf(p.x) - p.r * 0.2, p.r * (1 + 2.2 * u), p.r * (0.4 + 0.8 * u), 0, 0, Math.PI * 2); c.stroke(); return true; });
  c.restore(); water.tex.needsUpdate = true;
}
function paint(look) {
  const dark = look.ink.split(',')[0] > 128; // light pieces on black
  structMats[0].color.set(look.structTop); structMats[1].color.set(look.structSide); pocketSide.color.set(look.structSide);
  const ws = look.wallShade || [CONFIG.wallLit, CONFIG.wallDark], wk = ws.join(); // the pocket's walls: how bright facing the light / facing away, for this look
  if (wk !== wallKey) { wallKey = wk; pocketWalls.forEach(g => { shadeWalls(g, ws[0], ws[1]); g.attributes.color.needsUpdate = true; }); }
  rimMat.opacity = look.rim || 0; rimMat.visible = rimMat.opacity > 0;
  sky.groundColor.set(look.bg).multiplyScalar(CONFIG.bounceLight); // light bounced up off the ground onto sides and undersides
  const pf = look.pocketFloor || [0, 0, 0, 0]; floorTint.color.setRGB(pf[0] / 255, pf[1] / 255, pf[2] / 255, THREE.SRGBColorSpace); floorTint.opacity = pf[3];
  groundShadow.material.opacity = structShadow.opacity = look.shadow3d; shadowK = look.shadow3d;
  const ink = new THREE.Color(`rgb(${look.ink})`);
  blocks.forEach(b => { b.top.color.copy(ink); b.side.color.set(look.pieceSide); });
  const red = new THREE.Color(CONFIG.wrongFlashColor || '#e0262b'); // dropped in the wrong place over the logo: a quick red flash (2026-12-04, Eli)
  pieces.forEach(p => { const k = window.wrongFlash?.(p) || 0, b = blocks[p.id]; if (k > 0 && b) { b.top.color.lerp(red, k); b.side.color.lerp(red, k * 0.8); } });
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

// ---- a block let go on top of the others: its fall, with real physics (the others hold still) ----
function dropShape(q) { // the block's real shape for the physics, as a few convex chunks (its outline's hull filled in the notch round the circle: you could land on, or bounce off, nothing)
  const { S, Tm } = units();
  if (q._dropShapeS === S) return q._dropShape;
  const pts = outlinePoints(q, CONFIG.physArcStep).map(o => ({ x: o.x / S, y: -o.y / S })).filter((v, i, A) => { const o = A[(i - 1 + A.length) % A.length]; return Math.hypot(v.x - o.x, v.y - o.y) > 1e-4; });
  const area = pts.reduce((t, a, i) => { const b = pts[(i + 1) % pts.length]; return t + a.x * b.y - b.x * a.y; }, 0); if (area < 0) pts.reverse(); // counter-clockwise
  // (the cracks' rough edges smoothed a touch: far fewer chunks)
  q._dropParts = convexParts(simplifyLoop(pts, CONFIG.physSimplifyPx / S)); const shapes = q._dropParts.map(part => prism(part, -Tm / 2, Tm / 2));

  q._dropShapeS = S; return (q._dropShape = shapes);
}
function roughShape(q) { // one convex block round the whole piece: the others, in a let-go's landing worked out ahead (their every chunk made each step slow: the let-go froze. 2026-12-15, Eli)
  const { S, Tm } = units(); if (q._roughS === S) return q._rough; dropShape(q);
  const h = hull2(q._dropParts.flat()).map(a => ({ x: a[0], y: a[1] })); q._roughS = S; return (q._rough = [prism(h, -Tm / 2, Tm / 2)]);
}
function freshShape(q) { dropShape(q); const { Tm } = units(); return q._dropParts.map(part => prism(part, -Tm / 2, Tm / 2)); } // new shapes for each body, built from the same chunks (2026-12-14)
function simplifyLoop(P, tol) { // fewer points, staying within tol of the outline (Douglas–Peucker, on a closed loop)
  const dp = (a, b) => { // indices a..b along the loop
    let best = -1, bd = tol; const A = P[a], B = P[b % P.length];
    for (let i = a + 1; i < b; i++) { const d = segDist(P[i].x, P[i].y, A, B); if (d > bd) { bd = d; best = i; } }
    return best < 0 ? [a] : [...dp(a, best), ...dp(best, b)];
  };
  let far = 0, fd = 0; P.forEach((q, i) => { const d = Math.hypot(q.x - P[0].x, q.y - P[0].y); if (d > fd) { fd = d; far = i; } });
  const keep = [...dp(0, far), ...dp(far, P.length)];
  return keep.map(i => P[i % P.length]);
}
function convexParts(P) { // a simple polygon (counter-clockwise) → convex pieces: ear-clipped into triangles, then merged back while they stay convex
  const n = P.length, cross = (o, a, b) => (P[a].x - P[o].x) * (P[b].y - P[o].y) - (P[a].y - P[o].y) * (P[b].x - P[o].x);
  const inTri = (p, a, b, c) => { const s1 = cross(a, b, p), s2 = cross(b, c, p), s3 = cross(c, a, p); return s1 >= 0 && s2 >= 0 && s3 >= 0; };
  const idx = [...Array(n).keys()], tris = []; let guard = 0;
  while (idx.length > 3 && guard++ < 10000) {
    let cut = false;
    for (let k = 0; k < idx.length; k++) {
      const a = idx[(k - 1 + idx.length) % idx.length], b = idx[k], c = idx[(k + 1) % idx.length];
      if (cross(a, b, c) <= 1e-12) continue; // reflex or flat
      if (idx.some(m => m !== a && m !== b && m !== c && inTri(m, a, b, c))) continue;
      tris.push([a, b, c]); idx.splice(k, 1); cut = true; break;
    }
    if (!cut) { idx.splice(0, 1); } // (degenerate: drop a point)
  }
  if (idx.length === 3) tris.push([...idx]);
  let polys = tris.map(t => t.slice());
  const convex = q => q.every((v, i) => cross(q[(i - 1 + q.length) % q.length], v, q[(i + 1) % q.length]) >= -1e-12);
  let merged = true;
  while (merged) {
    merged = false;
    outer: for (let i = 0; i < polys.length; i++) for (let j = i + 1; j < polys.length; j++) {
      const A = polys[i], B = polys[j];
      for (let u = 0; u < A.length; u++) { const a = A[u], b = A[(u + 1) % A.length], v = B.findIndex((x, w) => x === b && B[(w + 1) % B.length] === a); if (v < 0) continue;
        const m = [...A.slice(u + 1), ...A.slice(0, u + 1)]; // b … a
        for (let w = 2; w < B.length; w++) m.push(B[(v + w) % B.length]); // B's other corners, from after a round to before b
        if (convex(m)) { polys[i] = m; polys.splice(j, 1); merged = true; break outer; } }
    }
  }
  return polys.map(q => q.map(k => P[k]));
}
function stackWorld() { // the ground, the screen edges and block materials, for blocks on top of each other
  const { S } = units(), world = new CANNON.World({ gravity: new CANNON.Vec3(0, 0, -9.82) });
  world.allowSleep = true; world.solver.iterations = 20;
  const gm = new CANNON.Material('ground'), bm = new CANNON.Material('block');
  world.addContactMaterial(new CANNON.ContactMaterial(gm, bm, { friction: CONFIG.stackFriction, restitution: CONFIG.stackBounce }));
  world.addContactMaterial(new CANNON.ContactMaterial(bm, bm, { friction: CONFIG.stackFriction, restitution: CONFIG.stackBounce, contactEquationStiffness: CONFIG.stackStiffness ?? 1e7, contactEquationRelaxation: CONFIG.stackRelax ?? 3 })); // (piece on piece: a touch softer, so a corner resting on another doesn't buzz. 2026-12-14, Eli)
  // the ground with the logo sunk into it (2026-12-04, Eli: "treat eh depression of the lgo like real landscape"): the pocket's floor one block down,
  // the ground round it and the circle in the middle solid up to ground level. (Pieces in their slots are added as blocks: flush, like flat ground)
  const dep = pocketD(units().T) / S, gp = new CANNON.Body({ mass: 0, material: gm, shape: new CANNON.Plane() }); gp.position.z = -dep; world.addBody(gp);
  if (dep > 0) {
    const [TL, TR, BR, BL] = TRAP.map(abs), M = Math.max(W, H), top = TL.y, bot = BL.y;
    [[{ x: -M, y: -M }, { x: W + M, y: -M }, { x: W + M, y: top }, { x: -M, y: top }], // above the logo
     [{ x: -M, y: bot }, { x: W + M, y: bot }, { x: W + M, y: H + M }, { x: -M, y: H + M }], // below
     [{ x: -M, y: top }, TL, BL, { x: -M, y: bot }], [TR, { x: W + M, y: top }, { x: W + M, y: bot }, BR], // left and right of it
     circlePts(abs(CIRCLE.c).x, abs(CIRCLE.c).y, CIRCLE.r * R, 32)] // the circle
      .forEach(poly => { const pr = prism(poly.map(q => ({ x: q.x / S, y: -q.y / S })), -dep, 0), b = new CANNON.Body({ mass: 0, material: gm }); b.addShape(pr.shape, pr.offset); world.addBody(b); });
  } else world.addBody(new CANNON.Body({ mass: 0, material: gm, shape: new CANNON.Plane() }));
  const w = W / S, h = H / S, t = 1, eh = 2; // the screen edges: walls just outside them
  staticBox(world, gm, -t / 2, -h / 2, eh / 2, t / 2, h / 2 + t, eh / 2); staticBox(world, gm, w + t / 2, -h / 2, eh / 2, t / 2, h / 2 + t, eh / 2);
  staticBox(world, gm, w / 2, t / 2, eh / 2, w / 2 + t, t / 2, eh / 2); staticBox(world, gm, w / 2, -h - t / 2, eh / 2, w / 2 + t, t / 2, eh / 2);
  // the ending, a piece pulled out: the rest, falling out onto the ground, bounce a little (2026-12-10, Eli: "make the pieces bounce a little bit more when you pull sa piece out during the ifnal seqwuence")
  const fm = new CANNON.Material('fallOut'), fb = CONFIG.pullOutBounce ?? CONFIG.stackBounce;
  [gm, bm, fm].forEach(m => world.addContactMaterial(new CANNON.ContactMaterial(m, fm, { friction: CONFIG.stackFriction, restitution: fb })));
  // a thrown piece bounces like the opening explosion (2026-12-15, Eli: "right now theyre sliding like theyre on ice, i want them to bounce the same way they would
  // from being flung by another piece or the initial explosion"): the explosion's own ground friction, bounce and ground softness (read from its settings, not
  // changed), till it slows (throwSlowSpeed); then it's back on the normal block material, so settling and stacking are as before
  const tm = new CANNON.Material('thrown');
  world.addContactMaterial(new CANNON.ContactMaterial(gm, tm, { friction: CONFIG.phys3dFriction, restitution: CONFIG.phys3dBounce, contactEquationStiffness: CONFIG.phys3dGroundStiffness, contactEquationRelaxation: 4 }));
  [bm, fm, tm].forEach(m => world.addContactMaterial(new CANNON.ContactMaterial(m, tm, { friction: CONFIG.phys3dFriction, restitution: CONFIG.phys3dBounce })));
  return { world, bm, fm, tm };
}
function prism(poly, z0, z1) { // a flat convex shape (meters, y up), from z0 up to z1. Returns { shape, offset }: built round its own middle (the physics wants that)
  const P = poly.reduce((t, a, i) => { const b = poly[(i + 1) % poly.length]; return t + a.x * b.y - b.x * a.y; }, 0) < 0 ? poly.slice().reverse() : poly, n = P.length, verts = [], faces = [];
  const cx = P.reduce((t, v) => t + v.x, 0) / n, cy = P.reduce((t, v) => t + v.y, 0) / n, cz = (z0 + z1) / 2;
  P.forEach(v => verts.push(new CANNON.Vec3(v.x - cx, v.y - cy, z0 - cz))); P.forEach(v => verts.push(new CANNON.Vec3(v.x - cx, v.y - cy, z1 - cz)));
  faces.push([...Array(n).keys()].map(i => n + i)); faces.push([...Array(n).keys()].reverse());
  for (let i = 0; i < n; i++) { const j = (i + 1) % n; faces.push([i, j, n + j, n + i]); }
  return { shape: new CANNON.ConvexPolyhedron({ vertices: verts, faces }), offset: new CANNON.Vec3(cx, cy, cz) };
}
const meshPose = (m, body) => { const { S } = units(); body.position.set(m.position.x / S, m.position.y / S, m.position.z / S); body.quaternion.set(m.quaternion.x, m.quaternion.y, m.quaternion.z, m.quaternion.w); };
const bodyVerts = b => b.shapes.flatMap((sh, k) => sh.vertices.map(v => v.vadd(b.shapeOffsets[k]))); // its corners, in its own frame
function contactKind(body, verts) { // how it's touching: flat on a face, along an edge, or on a corner (as in the throw)
  const { Tm } = units(), up = body.quaternion.vmult(new CANNON.Vec3(0, 0, 1)); if (Math.abs(up.z) > Math.cos(CONFIG.clatterFaceDeg * Math.PI / 180)) return 0;
  const zs = verts.map(v => body.quaternion.vmult(v).z).sort((a, b) => a - b); return zs[1] - zs[0] < CONFIG.clatterEdgeT * Tm ? 1 : 2;
}
// ---- live physics (2026-12-04, Eli: "if you pick up a block thats resting under another one, it doesnt phase through but has realistic and accurate
// physics for sliding/falling off"): the blocks resting on a picked-up one fall, slide or ride along as it moves, until they settle ----
let live = null; // { world, bm, held: { p, body } or null, dyn: [{ p, body, lastHit, lastTouch, off }], last, t }
// 2026-12-04 (Eli: "double check every scenario in which they touch"): one live world holds every loose piece as a real block (asleep until
// something touches it), the pieces in their slots as solid ground, and the piece in hand. Every pick-up, carry and drop happens in it.
function restsOn(q, p) { // q lies on top of p (higher, and overlapping it seen from above)
  const a = blocks[q.id].full.position, b = blocks[p.id].full.position, { T } = units();
  return a.z > b.z + T * 0.2 && Math.hypot(a.x - b.x, a.y - b.y) < (q.bound + p.bound) * R && !!sepVec(piecePts(p), piecePts(q));
}
function addShapes(body, q) { dropShape(q).forEach(sh => body.addShape(sh.shape, sh.offset)); }
function newBlock(bm) {
  const body = new CANNON.Body({ mass: 0.3, material: bm, linearDamping: CONFIG.stackDamping, angularDamping: CONFIG.stackSpinDamping });
  body.allowSleep = true; body.sleepSpeedLimit = 0.08; body.sleepTimeLimit = 0.2;
  return body;
}
function liveBuild(p) { // a fresh world from where everything is now, with p just picked up (in hand)
  const { world, bm, fm, tm } = stackWorld();
  const riding = new Set();
  const grow = r => pieces.forEach(q => { if (!riding.has(q) && q !== p && !q.clicked && blocks[q.id] && !blocks[q.id].flyV && restsOn(q, r)) { riding.add(q); grow(q); } });
  if (p) grow(p); // (p null: nothing in hand, everything loose)
  const dyn = [];
  pieces.forEach(q => {
    const b = blocks[q.id];
    if (q === p || !b) return;
    if (q.clicked) {
      // in its slot: solid, flush with the ground
      const o = new CANNON.Body({ mass: 0, material: bm }); addShapes(o, q); meshPose(b.full, o); world.addBody(o); return;
    }
    const body = newBlock(b.fallOut ? fm : bm); addShapes(body, q); meshPose(b.full, body); // (falling out: bouncier)
    const r = riding.has(q), stand = !r && standing(b.full); // standing on its edge: as tall as the piece in hand, so it can be knocked over by it (2026-12-07, Eli)
    // only what lies on the piece in hand touches it (and what's standing up); it floats over everything else
    if (!r && !stand) body.collisionFilterMask = ~32;
    world.addBody(body);
    const thrown = !!b.flyV;
    if (b.flyV) { body.velocity.copy(b.flyV.v); body.angularVelocity.copy(b.flyV.w); b.flyV = null; } // still flying from the explosion: it carries on
    else if (!r && !stand) body.sleep();
    b.drop = null; b.liveBody = body; b.liveOff = !r && !stand;
    dyn.push({ p: q, body, lastHit: -1e9, lastTouch: 0, off: !r && !stand, stand, thrown, loud: thrown, rider: r, fallOut: !!b.fallOut }); b.fallOut = false; // thrown: no speed cap until it has slowed on its own; loud: its first landing is a full throw clatter
  });
  let held = null;
  if (p) { const hb = new CANNON.Body({ mass: 0, type: CANNON.Body.KINEMATIC, material: bm, collisionFilterGroup: 32 }); addShapes(hb, p); meshPose(blocks[p.id].full, hb); world.addBody(hb); held = { p, body: hb }; }
  live = { world, bm, tm, held, dyn, last: performance.now(), t: 0 };
}
// a piece coming down: flat on a face, the face thud with a clatter blended in; on a corner or an edge, the clatter
// (2026-12-07, Eli: "blend the face thud with a clatter if possible, and play a clatter sound only like when there's an impact of a piece being dropped onto its corner")
function landSound(kind, speed, gain) {
  window.clatterHit?.(kind, speed, 0, gain);
  if (kind === 0 && CONFIG.faceBlendClatter) window.clatterHit?.(CONFIG.faceBlendContact ?? 2, speed, 0, gain * CONFIG.faceBlendClatter);
}
// a piece lying on the one in hand as it's pulled along or out from under it: it scrapes, faster the faster it's pulled (in the units slideOnBlocks
// gives, so scrapeStackFullSpeed is a pull of scrapePullFullSpeed). 2026-12-07, Eli: "when there's a slow pull or even a fast pull, that should be a scrape"
function pullOn(d) {
  d.pulled = false; if (!live.held || !(live.handSpeed > AUDIO.scrapePullMinSpeed)) return 0;
  const hb = live.held.body; // a piece that was on it when picked up (until it lands somewhere else: it often hops off the lift and slides down as it's pulled), or anything it's pushing
  if (!(d.rider && !d.off) && !live.world.contacts.some(eq => eq.enabled && ((eq.bi === d.body && eq.bj === hb) || (eq.bj === d.body && eq.bi === hb)))) return 0;
  d.pulled = true;
  return Math.max(live.handSpeed * AUDIO.scrapeStackFullSpeed / AUDIO.scrapePullFullSpeed, AUDIO.scrapeMinSpeed * 1.01); // (even a slow pull you can see)
}
function stackGain(hit) { // a knock's loudness: gentle ones soft (never silent: stackClatterFloor), hard ones up to stackClatterVolume (vs the throw)
  const k = Math.min(Math.max((hit - CONFIG.stackClatterMinSpeed) / (CONFIG.stackClatterFullSpeed - CONFIG.stackClatterMinSpeed), 0), 1), f = CONFIG.stackClatterFloor || 0;
  return CONFIG.stackClatterVolume * (f + (1 - f) * k * k);
}
function capSpeed(b, v, w, all) { // how fast it can go: across (or, all: in any direction) and spinning
  const hs = all ? b.velocity.length() : Math.hypot(b.velocity.x, b.velocity.y);
  if (hs > v) { const k = v / hs; b.velocity.x *= k; b.velocity.y *= k; if (all) b.velocity.z *= k; }
  const a = b.angularVelocity.length(); if (a > w) b.angularVelocity.scale(w / a, b.angularVelocity);
}
function liveStep() {
  if (!live) return;
  const { S } = units(), now = performance.now(), dt = Math.min(now - live.last, CONFIG.liveMaxDtMs ?? 50) / 1000; live.last = now; if (dt <= 0) return;
  if (live.held) {
    // the piece in hand: exactly where it's drawn (a copy that lagged behind dragged the others round like a rubber band),
    // moving at the speed it really moves, but pushing no harder than liveHandMaxSpeed
    const hb = live.held.body, m = blocks[live.held.p.id].full;
    const vo = live.held.p.vibOff, nx = (m.position.x - (vo ? vo.x : 0)) / S, ny = (m.position.y + (vo ? vo.y : 0)) / S, nz = m.position.z / S; // (without its music buzz)
    hb.velocity.set((nx - hb.position.x) / dt, (ny - hb.position.y) / dt, (nz - hb.position.z) / dt);
    { const raw = Math.hypot(hb.velocity.x, hb.velocity.y); live.handSpeed = (live.handSpeed || 0) + (raw - (live.handSpeed || 0)) * Math.min(1, dt / 0.12); } // how fast it's really being pulled (before the cap below, smoothed over ~0.1 s): the scrape's Speed for pieces on it
    const qn = new CANNON.Quaternion(m.quaternion.x, m.quaternion.y, m.quaternion.z, m.quaternion.w), dq = qn.mult(hb.quaternion.conjugate());
    if (dq.w < 0) { dq.x = -dq.x; dq.y = -dq.y; dq.z = -dq.z; dq.w = -dq.w; }
    const sh = Math.hypot(dq.x, dq.y, dq.z), k = sh > 1e-9 ? 2 * Math.atan2(sh, dq.w) / sh / dt : 0;
    hb.angularVelocity.set(dq.x * k, dq.y * k, dq.z * k);
    capSpeed(hb, CONFIG.liveHandMaxSpeed, CONFIG.liveHandMaxSpin, true);
    // it glides there across this frame's steps (jumping there in one go could land it inside the piece on top, which then got shot upward)
    live.handFrom = hb.position.clone(); live.handTo = new CANNON.Vec3(nx, ny, nz); live.qFrom = hb.quaternion.clone(); live.qTo = qn;
    // the ones riding on it wake when it moves (the engine doesn't wake a block when what holds it up moves away); held still, they can settle
    if (hb.velocity.length() > 0.01 || hb.angularVelocity.length() > 0.05) for (const d of live.dyn) if (!d.off) d.body.wakeUp();
  }
  const n = Math.max(1, Math.round(dt / STEP));
  for (let i = 0; i < n; i++) {
    if (live.held && live.handTo) { const hb = live.held.body, u = (i + 1) / n; live.handFrom.lerp(live.handTo, u, hb.position); live.qFrom.slerp(live.qTo, u, hb.quaternion); }
    for (const d of live.dyn) { d.pv = d.pv || new CANNON.Vec3(); d.pv.copy(d.body.velocity); }
    live.world.step(dt / n); live.t += dt / n * 1000;
    for (const d of live.dyn) {
      if (d.body.material === live.tm && Math.hypot(d.body.velocity.x, d.body.velocity.y) < (CONFIG.throwSlowSpeed ?? 0.4)) { d.body.material = live.bm; d.body.linearDamping = CONFIG.stackDamping; d.body.angularDamping = CONFIG.stackSpinDamping; } // (a hand throw slowed: normal block material again)
      if (d.thrown) { if (d.body.velocity.length() < CONFIG.liveMaxSpeed) d.thrown = false; else continue; } // (still flying from the explosion: its own speed)
      capSpeed(d.body, CONFIG.liveMaxSpeed, CONFIG.liveMaxSpin); if (d.body.velocity.z > CONFIG.liveMaxUp) d.body.velocity.z = CONFIG.liveMaxUp; // (nothing shoots upward)
    }
    for (const d of live.dyn) d.slide = Math.max(i ? d.slide || 0 : 0, seenSlide(d, live.t - d.lastHit > AUDIO.scrapeLandSkipMs ? ((pl => pl > 0 ? pl : slideOnBlocks(live.world.contacts, d.body, live.bm))(pullOn(d))) : 0, dt / n * 1000, d.pulled ? live.handSpeed : 0)); // sliding on or off another piece this frame (the scrape), but not just after a knock (that's the clatter), and only a slide you can see
    for (const d of live.dyn) { // knocks and landings (on the ground, another piece, into the logo): how suddenly it was stopped, as it touches something
      // (the contact's own speed is read after the engine has already stopped it, so landings mostly went unheard. 2026-12-04, Eli)
      if (tipped(d.body, CONFIG.knockedThudTiltDeg)) d.tilted = true; // up on an edge: coming down flat from here is the face thud
      if (d.body.sleepState === CANNON.Body.SLEEPING) { d.airFrom = null; d.fallOut = false; continue; } // (asleep: lying still, not in the air)
      if (!live.world.contacts.some(eq => (eq.bi === d.body || eq.bj === d.body) && eq.enabled)) { if (d.airFrom == null) d.airFrom = live.t; continue; }
      if (d.p.checkWrong) window.pieceTouched?.(d.p); // first touch after being let go: the page checks if it landed in a wrong spot (red flash)
      const hit = d.body.velocity.vsub(d.pv).length(), boost = d.dropped ? 1 : 10 ** ((CONFIG.knockedClatterDb || 0) / 20); // (pieces moved by others: louder. 2026-12-07, Eli)
      // a landing (after a moment in the air) and the flop onto its face always make a sound, however soft (2026-12-07, Eli: "there should never be no thud or no clatter")
      const landed = (d.airFrom != null && live.t - d.airFrom >= CONFIG.knockedLandAirMs) || (d.dropped && !d.landedOnce); d.airFrom = null; d.landedOnce = true; // (the one let go: its first touch is its landing)
      const thud = d.tilted && !tipped(d.body, CONFIG.clatterFaceDeg); if (thud) d.tilted = false;
      // only landings and the flop onto a face make a sound: the rattling as a piece is dragged along, pushed or pulled out from under is the
      // scrape now, not a clatter each bump (2026-12-07, Eli: "When there's a slow pull or something like that happening, I don't want repeated clatter sounds")
      if (landed && d.rider && live.held && !live.world.contacts.some(eq => eq.enabled && ((eq.bi === d.body && eq.bj === live.held.body) || (eq.bj === d.body && eq.bi === live.held.body)))) d.rider = false; // come down off the one in hand: no longer pulled along
      if (!(landed || thud || d.loud) || live.t - d.lastHit < 60) continue;
      d.lastHit = live.t; d.lastSound = thud ? 'thud' : 'land';
      if (d.fallOut) { // falling out of the ending (a piece pulled out): only clatters, loud-ish, on its edges and corners, no face thud (2026-12-08, Eli: "just have loud ish clattering on edges and corners as they fall out")
        const k = thud ? 1 : contactKind(d.body, bodyVerts(d.body)); d.loud = false;
        if (!window.fallOutSound) window.clatterHit?.(k === 0 ? 1 : k, Math.max(hit, CONFIG.stackClatterMinSpeed), 0, CONFIG.pullOutClatterGain * (0.75 + 0.25 * Math.min(hit / CONFIG.stackClatterFullSpeed, 1)));
        continue;
      }
      const onBlock = touchesBlock(live.world.contacts, d.body, live.bm), kind = thud ? 0 : contactKind(d.body, bodyVerts(d.body)), g = (d.loud ? 1 : stackGain(hit) * boost) * (onBlock ? 10 ** ((CONFIG.pieceOnPieceDb ?? 0) / 20) : 1); d.loud = false;
      if (!onBlock) liveRipple(d, hit, thud); // (2026-12-15, Eli: ripples where a dropped or thrown piece really hits the ground, never where it was let go) // (on another piece: louder. 2026-12-14, Eli)
      landSound(kind, Math.max(hit, CONFIG.stackClatterMinSpeed), g);
    }
  }
  if (live.held) {
    // come off the one in hand and lying below it: from now on it floats over (Eli: "it should be floating over")
    const hb = live.held.body;
    for (const d of live.dyn) {
      if (d.off) continue;
      if (d.stand) { if (tipped(d.body, 20)) continue; d.stand = false; d.lastTouch = live.t; } // standing: stays solid to the hand until it's been knocked flat
      if (live.world.contacts.some(eq => (eq.bi === d.body && eq.bj === hb) || (eq.bj === d.body && eq.bi === hb))) d.lastTouch = live.t;
      else if (live.t - d.lastTouch > 150 && d.body.position.z < hb.position.z) { d.off = true; d.body.collisionFilterMask &= ~32; blocks[d.p.id].liveOff = true; }
    }
  }
  if (!live.held && live.dyn.every(d => d.body.sleepState === CANNON.Body.SLEEPING)) liveEnd();
}
// a ripple where a piece in the live physics hits the ground (a drop, a throw, a knock): from the shape it touches down with, where it is now. Only hits hard
// enough to ripple (liveRippleMinSpeed: let go, it falls only a short way); its final flop onto its face ripples the whole face (faceRippleMinSpeed)
function liveRipple(d, hit, thud) {
  if (!window.groundHit || !window.rippleNow) return;
  const v = thud ? Math.max(hit, CONFIG.faceRippleMinSpeed ?? 0) : hit; if (v < (CONFIG.liveRippleMinSpeed ?? CONFIG.impactMinSpeed)) return; // (lower than the opening throw's: a piece let go falls only a short way)
  const b = d.body, r = { frames: [b.position.x, b.position.y, b.position.z, b.quaternion.x, b.quaternion.y, b.quaternion.z, b.quaternion.w] };
  const { S } = units(); window.groundHit(b.position.x * S, -b.position.y * S, v, window.rippleNow(), footprint(d.p, r, 0, v, thud));
}
function liveEnd() { // everything has settled: each stays exactly as it lies until picked up
  if (!live) return;
  const { S, T } = units();
  for (const d of live.dyn) {
    const b = blocks[d.p.id], o = d.body; b.liveBody = null; b.liveOff = false;
    const sx = o.position.x * S, sy = -o.position.y * S;
    // (a runaway: it just lies flat where it is)
    if (o.position.z * S > 4 * T || sx < 0 || sx > W || sy < 0 || sy > H) { b.drop = null; continue; }
    b.drop = { frames: [o.position.x, o.position.y, o.position.z, o.quaternion.x, o.quaternion.y, o.quaternion.z, o.quaternion.w], hits: [], hit: 0, t0: performance.now() };
  }
  live = null;
}
// letting go of a piece while moving it throws it (2026-12-15, Eli: "if you let go of a piece with some momentum it keeps going and can bounce/hit the ground ...
// dont make it easy to throw super fast, just a little momentum"): throwCarry of the hand's speed (smoothed: the drag's own speed, p.sv), easing off toward
// throwMaxSpeed (a fast flick gets only a little more than a gentle one), and a slight forward tumble so it catches an edge and hops as it lands.
// The same for the real throw and the landing worked out ahead (the red flash)
function throwVel(p, z0) { // z0: the height it's let go from (m), for the flip's timing
  const { S, Tm } = units(), v = p.sv || { x: 0, y: 0 }, k = (CONFIG.throwCarry ?? CONFIG.dropCarry) / S, mx = CONFIG.throwMaxSpeed ?? CONFIG.dropMaxSpeed;
  let vx = v.x * k, vy = -v.y * k; const sp = Math.hypot(vx, vy); if (sp < (CONFIG.throwMinSpeed ?? 0.05)) return { vx: 0, vy: 0, vz: 0, wx: 0, wy: 0, wz: 0 };
  const g = mx * Math.tanh(sp / mx) / sp; vx *= g; vy *= g; const s2 = sp * g, tu = CONFIG.throwTumble ?? 0; // (soft cap)
  const soft = Math.min(1, s2 / (CONFIG.throwSpinFullSpeed ?? 2)) ** (CONFIG.throwSpinCurve ?? 1); // (a gentle let-go hardly turns: spin and tumble grow with the throw, full by throwSpinFullSpeed. 2026-12-15, Eli: "if you're not throwing it very hard, it shouldn't really rotate. Maybe a tiny bit, but at least scale it")
    let vz = Math.min(s2 * (CONFIG.throwUp ?? 0), CONFIG.throwUpMax ?? 0), roll = tu * soft; const side = (p.id % 2 ? 1 : -1) * soft; // a little hop up (as the explosion's pieces leave upward), and a flat spin (its way: fixed per piece, so the landing worked out ahead matches)
  // thrown hard: it flips end over end in the air (2026-12-15, Eli: "if its thrown harder, it to flip in the air and do a tumble where it hits some corners and
  // edges"). A higher hop and a forward roll timed to turn it just short of once round by the time it's down, so it comes down on its leading edge or corners,
  // tumbles on over and ends right side up
  const ff = CONFIG.throwFlipFrom;
  if (ff != null && s2 >= ff && p._flipTurns !== 0) {
    vz = Math.max(vz, CONFIG.throwFlipUp ?? 2.2); const h = Math.max(0, (z0 ?? Tm) - Tm / 2), G = 9.82, tf = (vz + Math.sqrt(vz * vz + 2 * G * h)) / G; // time in the air
    roll = 2 * Math.PI * (p._flipTurns ?? CONFIG.throwFlipTurns ?? 0.9) / tf / s2; // (rad/s per m/s, along the way it's going)
  }
  return { vx, vy, vz, wx: -vy * roll, wy: vx * roll, wz: side * s2 * (CONFIG.throwSpin ?? 0) }; // (rolling forward: the leading edge dips. It was the other way round, backspin, till 2026-12-15: Eli: "as soon as I'd release it, it would ... bounce back the direction from which I threw it": the big disc pieces' back edge hit first and the spin threw them back)
}
// a hard throw's flip, checked: a few amounts of turn tried in the drop worked out ahead, the first that ends right side up is kept. None does: no flip.
// (Was chosen on every let-go till 2026-12-15: it froze the let-go, see provisionalFlip. Now for the tests, _throwTest)
function pickFlip(p) {
  const key = (p.sv?.x || 0) + ',' + (p.sv?.y || 0); if (p._flipKey === key) return; p._flipKey = key; p._flipTurns = undefined;
  const ff = CONFIG.throwFlipFrom; if (ff == null) return;
  const t0 = performance.now(), tries = CONFIG.throwFlipTries ?? [0.9, 1.0, 0.8, 1.1, 0.7, 1.2];
  p._flipTurns = tries[0]; { const tv = throwVel(p); if (Math.hypot(tv.vx, tv.vy) < ff) { p._flipTurns = undefined; return; } } // (not thrown hard enough to flip)
  for (const t of tries) {
    p._flipTurns = t; const r = dropSim(p), F = r.frames, n = F.length / 7 - 1, qx = F[n * 7 + 3], qy = F[n * 7 + 4];
    if (1 - 2 * (qx * qx + qy * qy) > 0.9) return; // (its top still facing up)
    if (performance.now() - t0 > (CONFIG.throwFlipMaxMs ?? 60)) break;
  }
  p._flipTurns = 0; // (no flip that lands well: just the hop)
}
// (2026-12-15, Eli: "when you release it ... there's a little like pause or jitter": pickFlip's tries, each a whole drop worked out on the let-go, froze it
// for a moment, up to ~0.2 s.) Now a hard throw just flips by the first amount. (Worked out ahead or not, the real throw's tumble lands face down about as
// often: 2 to 5 in 10 in tests; picking it up turns it back over.) pickFlip is kept for the tests
function provisionalFlip(p) { // the first amount of turn, if it's thrown hard enough to flip
  const key = (p.sv?.x || 0) + ',' + (p.sv?.y || 0); if (p._provKey === key) return; p._provKey = key; p._flipKey = null; p._flipTurns = undefined;
  const ff = CONFIG.throwFlipFrom; if (ff == null) return;
  p._flipTurns = (CONFIG.throwFlipTries ?? [0.9])[0]; const tv = throwVel(p); if (Math.hypot(tv.vx, tv.vy) < ff) p._flipTurns = undefined;
}
// after: stop this long (ms) after its first touch (the let-go's red flash only needs the landing worked out: a whole 3 s drop froze the throw for a moment.
// 2026-12-15, Eli: "when you release it ... there's a little like pause or jitter"). rough: the others as one block each (quicker)
function dropSim(p, after, rough) {
  const { S } = units(), { world, bm, tm } = stackWorld(), pose = meshPose, have = q => drag?.piece !== q && !!blocks[q.id], meshOf = q => blocks[q.id].full;
  pieces.forEach(q => { // the others, where they lie now (pieces in their slots too: they fill the pocket flush with the ground)
    if (q === p || !have(q)) return;
    const o = new CANNON.Body({ mass: 0, material: bm }); (rough ? roughShape(q) : dropShape(q)).forEach(sh => o.addShape(sh.shape, sh.offset)); pose(meshOf(q), o); world.addBody(o);
  });
  const body = new CANNON.Body({ mass: 0.3, material: bm, linearDamping: 0.05, angularDamping: 0.1 }); dropShape(p).forEach(sh => body.addShape(sh.shape, sh.offset));
  body.allowSleep = true; body.sleepSpeedLimit = CONFIG.dropSleepSpeed ?? 0.05; body.sleepTimeLimit = CONFIG.dropSleepTime ?? 0.25;
  // where it was let go, level (the lean it had while dragged could bury a corner in the block below: the push-out flipped it), and above any block under it
  const m = meshOf(p), ax = new THREE.Vector3(1, 0, 0).applyQuaternion(m.quaternion), { T } = units(); let z = m.position.z;
  pieces.forEach(q => { if (q === p || !have(q)) return; const om = meshOf(q);
    if (Math.hypot(om.position.x - m.position.x, om.position.y - m.position.y) < (q.bound + p.bound) * R) z = Math.max(z, om.position.z + T + 0.5); });
  body.position.set(m.position.x / S, m.position.y / S, z / S); body.quaternion.setFromAxisAngle(new CANNON.Vec3(0, 0, 1), Math.atan2(ax.y, ax.x));
  const tv = throwVel(p, z / S);
  body.velocity.set(tv.vx, tv.vy, tv.vz); body.angularVelocity.set(tv.wx, tv.wy, tv.wz); // how it was moving: thrown (see throwVel)
  if (tv.vx || tv.vy) body.material = tm; // (bouncing as in the explosion until it slows: see stackWorld)
  const frames = [], hits = [], slides = [], touch = [], max = Math.round(3 / STEP), verts = bodyVerts(body), vw = new CANNON.Vec3(), up = new CANNON.Vec3(), zUp = new CANNON.Vec3(0, 0, 1), { Tm } = units(); let lastHit = -99, lastAir = 0, landedOnce = false, wasTipped = false;
  const airF = Math.round(CONFIG.knockedLandAirMs / FRAME_MS), tippedUp = b => tipped(b, CONFIG.knockedThudTiltDeg);
  const contact = () => { // how it's touching: flat on a face, along an edge, or on a corner (as in the throw)
    body.quaternion.vmult(zUp, up); if (Math.abs(up.z) > Math.cos(CONFIG.clatterFaceDeg * Math.PI / 180)) return 0;
    const zs = verts.map(v => body.quaternion.vmult(v, vw).z).sort((a, b) => a - b); return zs[1] - zs[0] < CONFIG.clatterEdgeT * Tm ? 1 : 2;
  };
  let step0 = 0; const liveLike = after != null; let thrownL = !!(tv.vx || tv.vy); // (liveLike: worked out ahead for the real throw, so held to its limits)
  if (after != null) { // (worked out ahead for the let-go: while it's in the air, well above anything it could touch, it's stepped on its own, with nothing to check it against: most of the cost was there. 2026-12-15, Eli: a pause on letting go)
    const tops = []; world.bodies.forEach(o => { if (o.type !== CANNON.Body.STATIC || o.shapes[0] instanceof CANNON.Plane) return; o.updateAABB(); if (o.aabb.upperBound.z < 1.5) tops.push(o.aabb); }); // (the screen-edge walls, 2 m tall, aside: kept off by the screen check)
    const air = new CANNON.World({ gravity: new CANNON.Vec3(0, 0, -9.82) }), rad = body.boundingRadius, w = W / S, h = H / S, vs = bodyVerts(body), tv0 = new CANNON.Vec3(); air.addBody(body);
    const low = () => { let z = Infinity; for (const v of vs) { body.quaternion.vmult(v, tv0); if (tv0.z < z) z = tv0.z; } return body.position.z + z; }; // (its lowest corner)
    const zTop = () => { let z = 0; const x = body.position.x, y = body.position.y; for (const a of tops) if (x + rad > a.lowerBound.x && x - rad < a.upperBound.x && y + rad > a.lowerBound.y && y - rad < a.upperBound.y && a.upperBound.z > z) z = a.upperBound.z; return z; }; // (the highest thing it could come down on, within its reach)
    const clear = () => low() > zTop() + 0.005 && body.position.x > rad && body.position.x < w - rad && body.position.y < -rad && body.position.y > -h + rad;
    while (step0 < max && clear()) { air.step(STEP); if (step0 % REC === 0) { frames.push(body.position.x, body.position.y, body.position.z, body.quaternion.x, body.quaternion.y, body.quaternion.z, body.quaternion.w); slides.push(0); touch.push(false); } step0++; }
    air.removeBody(body);
  }
  world.addBody(body);
  for (let step = step0; step < max; step++) {
    world.step(STEP);
    if (liveLike) { if (thrownL && body.velocity.length() < CONFIG.liveMaxSpeed) thrownL = false; if (!thrownL) { capSpeed(body, CONFIG.liveMaxSpeed, CONFIG.liveMaxSpin); if (body.velocity.z > CONFIG.liveMaxUp) body.velocity.z = CONFIG.liveMaxUp; } } // (held to what the real throw is held to once it slows: see liveStep)
    if (step % REC === 0) {
      frames.push(body.position.x, body.position.y, body.position.z, body.quaternion.x, body.quaternion.y, body.quaternion.z, body.quaternion.w);
      const fi = frames.length / 7 - 1; let hit = 0; // each knock: on another block or the ground (2026-12-04, Eli: "soft clatter effects for when the pieces are dropped on eachother")
      for (const eq of world.contacts) if ((eq.bi === body || eq.bj === body) && eq.enabled) hit = Math.max(hit, Math.abs(eq.getImpactVelocityAlongNormal()));
      const touching = hit > 0 || world.contacts.some(eq => (eq.bi === body || eq.bj === body) && eq.enabled);
      if (tippedUp(body)) wasTipped = true;
      const flop = touching && wasTipped && contact() === 0; if (flop) wasTipped = false;
      if (touching && (fi - lastAir >= airF || !landedOnce || flop) && fi - lastHit > 6) { hits.push([fi, Math.max(hit, CONFIG.stackClatterMinSpeed), contact()]); lastHit = fi; } // a landing or a flop (not each rattle: 2026-12-07, Eli)
      if (after != null && hits.length && (fi - hits[0][0]) * FRAME_MS >= after) break;
      if (touching) { landedOnce = true; lastAir = fi; } // (lastAir: the last frame it was touching something, so fi - lastAir is how long it's been in the air)
      slides.push(slideOnBlocks(world.contacts, body, bm)); touch.push(touchesBlock(world.contacts, body, bm)); // sliding along another piece (the scrape); touching one at all
      { const on = world.contacts.some(eq => eq.enabled && (eq.bi === body || eq.bj === body)), slow = body.velocity.length() + body.angularVelocity.length() * 0.1 < (CONFIG.dropSettleSpeed ?? 0.3), dmp = CONFIG.dropTouchDamping ?? 0.9; // resting on something (another piece, a ledge) and nearly still: settle it (a corner on another piece kept buzzing. 2026-12-14, Eli)
        if (!liveLike) { body.linearDamping = body.material === tm ? 0.05 : on && slow ? dmp : 0.05; body.angularDamping = on && slow ? dmp : 0.1; } }
    }
    if (body.material === tm && Math.hypot(body.velocity.x, body.velocity.y) < (CONFIG.throwSlowSpeed ?? 0.4)) { body.material = bm; if (liveLike) { body.linearDamping = CONFIG.stackDamping; body.angularDamping = CONFIG.stackSpinDamping; } } // (slowed: normal friction again)
    if (body.sleepState === CANNON.Body.SLEEPING) break;
    if (step % REC === 0) { const fi = frames.length / 7 - 1, w = Math.round((CONFIG.dropStillMs ?? 250) / FRAME_MS), o = (fi - w) * 7; // (2026-12-14, Eli: a corner resting on another piece buzzed:
      if (landedOnce && fi >= w) { const dp = Math.hypot(frames[o] - body.position.x, frames[o + 1] - body.position.y, frames[o + 2] - body.position.z) * S, q = body.quaternion; // the engine kept it jittering in place, never quite asleep)
        const dot = Math.abs(frames[o + 3] * q.x + frames[o + 4] * q.y + frames[o + 5] * q.z + frames[o + 6] * q.w);
        if (dp < (CONFIG.dropStillPx ?? 1.5) && dot > Math.cos((CONFIG.dropStillDeg ?? 1) * Math.PI / 360)) break; } } // hardly moved for a moment: it's resting where it is
  }
  frames.push(body.position.x, body.position.y, body.position.z, body.quaternion.x, body.quaternion.y, body.quaternion.z, body.quaternion.w); slides.push(0); touch.push(touch.length ? touch[touch.length - 1] : false);
  scrapeOnlyOff(slides, touch); scrapeOnlySeen(slides);
  return { frames, hits, slides };
}
// landing on another piece is the clatter, not a scrape: each stretch of touching another piece has no scrape for its first moments (the
// hit and its skid); sliding around on it after that, or off it, still scrapes. (2026-12-07, Eli: "dont playt eh scrape when one piece drops
// onto another, that should be a clatter sound", then: "you can still have some scraping while one pice is sliding around on another, just
// shoulnt be there when its just hit another")
function scrapeOnlyOff(slides, touch) {
  const skip = Math.round(AUDIO.scrapeLandSkipMs / FRAME_MS);
  for (let i = 0; i < touch.length;) {
    if (!touch[i]) { i++; continue; }
    let j = i; while (j < touch.length && touch[j]) j++; // touching from i to j-1
    for (let k = i; k < Math.min(j, i + skip); k++) slides[k] = 0;
    i = j;
  }
}
// a scrape only for a slide you can see: moving at least scrapeMinSpeed, for at least scrapeMinTravel without stopping; silent the moment it stops
// (2026-12-07, Eli: "I want the slides to be reserved for when you can really see motion happening ... mapped to when there's motion and stop when there's not")
function scrapeOnlySeen(slides) {
  const min = AUDIO.scrapeMinSpeed, gap = Math.round(AUDIO.scrapeGapMs / FRAME_MS), dt = FRAME_MS / 1000;
  for (let i = 0; i < slides.length;) {
    if (!(slides[i] > min)) { slides[i] = 0; i++; continue; }
    let j = i, last = i, travel = 0; // a run of sliding (short stops inside it are bridged)
    while (j < slides.length && (slides[j] > min || j - last <= gap)) { if (slides[j] > min) { last = j; travel += slides[j] * dt; } j++; }
    for (let k = i; k < j; k++) slides[k] = travel < AUDIO.scrapeMinTravel || k > last ? 0 : slides[k] > min ? slides[k] : slides[k - 1]; // (a short stop inside: carries on)
    i = last + 1;
  }
}
// live: the same, as it happens (it starts once it has slid scrapeMinTravel)
function seenSlide(d, s, dtMs, real = 0) { // real: how far it's really moving (a pull: the hand's speed), for scrapeMinTravel
  if (s > AUDIO.scrapeMinSpeed) { if (live.t - (d.slideLast ?? -1e9) > AUDIO.scrapeGapMs) d.travel = 0; d.slideLast = live.t; d.travel = (d.travel || 0) + Math.max(s, real) * dtMs / 1000; return d.seenS = d.travel >= AUDIO.scrapeMinTravel ? s : 0; }
  return live.t - (d.slideLast ?? -1e9) <= AUDIO.scrapeGapMs ? d.seenS || 0 : (d.seenS = 0); // (a short stop inside a slide: carries on)
}
function touchesBlock(contacts, body, bm) { return contacts.some(eq => eq.enabled && (eq.bi === body || eq.bj === body) && (eq.bi === body ? eq.bj : eq.bi).material === bm); }
const zUpV = new CANNON.Vec3(0, 0, 1), upV = new CANNON.Vec3();
function tipped(body, deg) { body.quaternion.vmult(zUpV, upV); return Math.abs(upV.z) < Math.cos(deg * Math.PI / 180); } // tilted over an edge (either way up)
function standing(mesh) { const u = new THREE.Vector3(0, 0, 1).applyQuaternion(mesh.quaternion); return Math.abs(u.z) < Math.cos(CONFIG.standDeg * Math.PI / 180); } // up on its edge (a block's mesh; lying upside down is flat, not standing)
// how fast a body slides along another piece it touches (m/s, along their touching faces; 0 = not touching one). Pieces are the bodies with the block material
function slideOnBlocks(contacts, body, bm) {
  let best = 0;
  for (const eq of contacts) {
    if (!eq.enabled || (eq.bi !== body && eq.bj !== body)) continue;
    const other = eq.bi === body ? eq.bj : eq.bi; if (other.material !== bm) continue; // (the ground and the pocket: not a scrape)
    if (other.position.z > body.position.z) continue; // only the piece on top makes the sound (both made it: a doubled scrape, 2026-12-06)
    // where they touch (a piece turning on a corner: its middle moves, the corner doesn't. That read as a slide, 2026-12-07, Eli)
    const rb = eq.bi === body ? eq.ri : eq.rj, ro = eq.bi === body ? eq.rj : eq.ri;
    const rv = body.velocity.vadd(body.angularVelocity.cross(rb)).vsub(other.velocity.vadd(other.angularVelocity.cross(ro)));
    const n = eq.ni, vn = rv.dot(n), tx = rv.x - n.x * vn, ty = rv.y - n.y * vn, tz = rv.z - n.z * vn;
    best = Math.max(best, Math.hypot(tx, ty, tz));
  }
  return best;
}

window.Scene3D = {
  ok: false,
  crackedOutline: p => insetPoints(p, scaled(CONFIG.introGap3dPx ?? CONFIG.introGapPx) / 2 * R), // a piece's cracked shape, screen px around its center (for checking shapes)
  wornOutline: p => insetPoints(p, Math.max(scaled(CONFIG.introGap3dPx ?? CONFIG.introGapPx) / 2 * R, 0.5)), // a piece's chipped shape, screen px around its center
  planProgress: () => ready ? 1 : planFrac, // 0..1: how far along working out the throw is (for the loading logo)
  planned: () => !!ready, // the throw is worked out ahead (the page waits for it before fading in: 2026-12-05, Eli)
  edge,
  // the explosion click: throw the pieces (worked out ahead of time if possible). false = couldn't (then: the scripted flight)
  start() {
    ensure();
    planJob = null; plan = ready && ready.key === sizeKey() ? ready : makePlan(); ready = null; blend = null;
    if (!plan) return false;
    const lead = Math.min(...pieces.map(p => plan[p.id].delay)) * 1000; // the first piece leaves the instant you click (it waited ~40 ms: Eli's friend felt it, 2026-12-05); the rest keep their spacing
    pieces.forEach(p => {
      const r = plan[p.id];
      let a = -r.yaw; a = Math.atan2(Math.sin(a), Math.cos(a)); // where it ends up is its scattered spot; its resting turn is its start angle
      p._hit = 0; p._roll = 0; p._knock = 0; p.delay = r.delay * 1000 - lead; p.target = r.end; p.startAngle = a; p.startDist = Math.max(Math.hypot(r.end.x - p.slot.x, r.end.y - p.slot.y), 1e-3);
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
      const m = show(b, true); // the cracked shape (worn corners, uneven edges) all the way through the throw (2026-12-05, Eli: "keep it consistent")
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
      if (AUDIO.scrapeInThrow) window.scrapeAt?.(p.id, tm >= 0 && tm < p.flightMs ? r.slide[Math.min(f.i, r.slide.length - 1)] || 0 : 0); // the slide sound
    });
    logoGroup.scale.set(1, 1, 1); logoGroup.position.set(0, 0, 0); ghostRoot.visible = false;
    draw();
    return done;
  },
  // after the throw: ease from where physics left each block into its resting pose (no jump)
  // grabbing a piece that has landed while others are still in the air (2026-12-04, Eli: "pick up and move blocks before the last one has fully landed")
  landed(p, el) { return !plan || el - (p.delay || 0) >= p.flightMs; },
  // the throw stops playing back; every piece still moving carries on in the live physics from exactly where it is, at the speed it was going
  takeOver(el) {
    if (!plan) return;
    const dt = FRAME_MS / 1000;
    pieces.forEach(p => {
      const r = plan[p.id], b = blocks[p.id], tm = el - (p.delay || 0);
      if (!r || !b || tm >= p.flightMs) return;
      const F = r.frames, n = F.length / 7, i = Math.min(Math.max(Math.floor(tm / FRAME_MS), 0), n - 2), j = i + 1;
      const v = new CANNON.Vec3((F[j * 7] - F[i * 7]) / dt, (F[j * 7 + 1] - F[i * 7 + 1]) / dt, (F[j * 7 + 2] - F[i * 7 + 2]) / dt);
      const qa = new CANNON.Quaternion(F[i * 7 + 3], F[i * 7 + 4], F[i * 7 + 5], F[i * 7 + 6]), qb = new CANNON.Quaternion(F[j * 7 + 3], F[j * 7 + 4], F[j * 7 + 5], F[j * 7 + 6]);
      const dq = qb.mult(qa.conjugate()); if (dq.w < 0) { dq.x = -dq.x; dq.y = -dq.y; dq.z = -dq.z; dq.w = -dq.w; }
      const sh = Math.hypot(dq.x, dq.y, dq.z), k = sh > 1e-9 ? 2 * Math.atan2(sh, dq.w) / sh / dt : 0;
      b.flyV = { v, w: new CANNON.Vec3(dq.x * k, dq.y * k, dq.z * k) };
    });
    plan = null; blend = null;
  },
  endFlight(now) { blend = { start: now, from: blocks.map(b => { const m = b.full; return { p: m.position.clone(), q: m.quaternion.clone() }; }) }; plan = null; },
  // every other moment: the page says where each piece is (items: {p, s, a, ang, held}), and the 3D follows
  render({ items, look, now, logoScale = 1, flat = false }) {
    ensure(); paint(look);
    if (riseWallMesh) { // the ending's wall: up with the chord coming (rise.glow: 0 at the jump, 1 at the slam), down with the slam (or a piece pulled out)
      const { T } = units(), dt = Math.min(now - (riseWallT || now), 100), top = CONFIG.riseWallHeight * T; riseWallT = now;
      const target = phase === 'rising' && rise && !rise.slammed ? top * (rise.glow || 0) : 0;
      riseWallH = target >= riseWallH ? target : Math.max(target, riseWallH - top * dt / CONFIG.riseWallDownMs);
      riseWallMesh.visible = riseWallH > 0.3; riseWallMesh.scale.z = Math.max(riseWallH, 0.001);
    }
    if (circleFillMesh) { // the circle filling up to the chord, emptied with the slam (or a piece pulled out)
      let g = CONFIG.circleFill && phase === 'rising' && rise && !rise.slammed ? Math.min(Math.max(rise.glow || 0, 0), 1) : 0, drain = 0;
      // the slam: as the pieces fly down into their spots, the water rushes down out of the circle with them, speeding up the same way (2026-12-08, Eli: "when the finla slam
      // happen,s have the waves also visibly go down, like they rush downward reveleaing just hte wwhite circle, int eh same time as the pieces fly down into their spots")
      const dms = CONFIG.waterDrainMs ?? CONFIG.slamMs; if (g > 0 && rise.slamAt != null && now >= rise.slamAt - dms) { drain = Math.min((now - (rise.slamAt - dms)) / dms, 1); g *= 1 - drain * drain; } // (gone by the slam)
      circleFillMesh.visible = g > 0.002;
      if (circleFillMesh.visible) drawWater(g, look, now, drain); else { water.bubbles.length = 0; water.pops.length = 0; }
    }
    const { T } = units(), byId = new Map((items || []).map(it => [it.p.id, it]));
    const k = blend ? Math.min((now - blend.start) / CONFIG.swap3dMs, 1) : 1, ke = 1 - Math.pow(1 - k, 3);
    liveStep(); // blocks riding on a picked-up one
    const ck = crackK(), cKey = phase === 'cracking' ? ck : 'even'; // the cracks forming after the first click: they run out from the circle, widening; after that, even gaps
    if (cKey !== crackShown) { crackShown = cKey; const hw = scaled(CONFIG.introGap3dPx ?? CONFIG.introGapPx) / 2 * R, wa = phase === 'cracking' ? crackWidth(hw, ck) : null; pieces.forEach(p => { const b = blocks[p.id]; if (b && b.inset) setInset(b, p, hw, wa); }); }
    pieces.forEach(p => { const b = blocks[p.id]; if (b) b.full.children[0].visible = phase !== 'intro'; }); // before the click: one flat logo, no edge lines along the cuts
    pieces.forEach(p => {
      const i = p.id, b = blocks[i], it = byId.get(p.id);
      let x, y, z = T / 2, q, a = 1, inset;
      // just picked up lying tipped or upside down: it turns upright in the hand instead of snapping (that looked like a jump to another spot)
      if (it && it.held && !b.wasHeld) { const up = new THREE.Vector3(0, 0, 1).applyQuaternion(b.full.quaternion); if (up.z < 0.99) { b.pickQ = b.full.quaternion.clone(); b.pickT = now; } }
      b.wasHeld = !!(it && it.held);
      if (it && b.drop && it.held) b.drop = null; // picked up: back in the hand
      if (it && b.liveBody && it.held) b.liveBody = null;
      if (it && b.seat && !it.held) { // being pulled into its slot
        const u = Math.min((now - b.seat.t0) / b.seat.ms, 1), e = u * u * u, s = toScreen(p.slot), zEnd = T / 2 - pocketD(T);
        x = lerp(b.seat.p0.x, s.x, e); y = lerp(b.seat.p0.y, -s.y, e); z = lerp(b.seat.p0.z, zEnd, e); q = b.seat.q0.clone().slerp(zq(0), Math.min(1, u * 1.6)); a = it.a; inset = true;
        b.h = z - T / 2; b.vh = 0; b.tx = b.ty = b.tvx = b.tvy = 0;
        const [s0, s1] = AUDIO.scrapeSeat; window.scrapeAt?.(p.id, (s0 + (s1 - s0) * u) * AUDIO.scrapeFullSpeed); // the scrape as it slides in, then the thunk (2026-12-06, Eli)
        if (u >= 1) { b.seat = null; window.stopScrape?.(p.id); }
      } else if (it && b.liveBody && !it.held) { // riding on a picked-up block: live physics
        const ld = live && live.dyn.find(d => d.body === b.liveBody), sl = ld ? ld.slide || 0 : 0; window.scrapeAt?.(p.id, sl > AUDIO.scrapeMinSpeed ? sl : 0, AUDIO.scrapeStackFullSpeed); // sliding along another piece
        const { S } = units(), o = b.liveBody; x = o.position.x * S; y = o.position.y * S; z = o.position.z * S; q = new THREE.Quaternion(o.quaternion.x, o.quaternion.y, o.quaternion.z, o.quaternion.w); a = it.a; b.h = z - T / 2; b.vh = 0; b.tx = b.ty = b.tvx = b.tvy = 0; inset = true;
      } else if (it && b.drop) { // dropped onto the other blocks: the physics fall plays back, and it stays as it landed
        const f = frameAt(b.drop, now - b.drop.t0), sl = b.drop.slides ? b.drop.slides[Math.min(f.i, b.drop.slides.length - 1)] || 0 : 0; window.scrapeAt?.(p.id, sl > AUDIO.scrapeMinSpeed ? sl : 0, AUDIO.scrapeStackFullSpeed); // sliding along another piece
        x = f.x; y = f.y; z = f.z; q = f.q; a = it.a; b.h = z - T / 2; b.vh = 0; b.tx = b.ty = b.tvx = b.tvy = 0; inset = true;
      } else if (it) {
        x = it.s.x; y = -it.s.y; q = zq(it.ang); a = it.a;
        const dt = b.t ? Math.min(now - b.t, 100) : 16; b.t = now;
        if (flat) { z += (p.air || 0) * CONFIG.flyHeight * T; b.h = 0; b.vh = 0; } // the scripted flight
        else { // held up; anything over the frame rides on top of its walls; in its slot, it sinks into the pocket; let go, it drops and bounces
          const dep = pocketD(T), inPocket = dep > 0 && (phase === 'intro' || phase === 'cracking' || phase === 'snapping' || phase === 'rising' || (p.clicked && !it.held)); // held over its spot: floats there until let go
          const want = dep ? 0 : overFrame(p, it.s.x, it.s.y, it.ang) ? 1 : 0;
          b.over = (b.over || 0) + (want - (b.over || 0)) * (1 - Math.exp(-dt / CONFIG.overFrameMs));
          const target = inPocket ? -dep : Math.max(it.held ? (p.lift || 0) * Math.max(CONFIG.liftHeight, (p.holdLevel || 0) + CONFIG.holdClearance) * T : (p.base || 0) * T, b.over * (CONFIG.logoWallHeight * T + 1)); // let go on another piece: rests on top of it (p.base blocks up)
          b.h = b.h || 0; b.vh = b.vh || 0;
          if (phase === 'intro' || phase === 'cracking') { b.h = target; b.vh = 0; }
          else if (phase === 'rising') { b.h = -dep + ((p.riseTo || 0) * T + dep) * (p.riseFrac || 0) + (p.riseBob || 0) * T; b.vh = 0; } // the ending: up out of the pocket to its own height, then slammed down (2026-12-06, Eli)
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
          if (b.pickQ) { const u = Math.min((now - b.pickT) / CONFIG.pickUprightMs, 1); if (!it.held || u >= 1) b.pickQ = null; else q = b.pickQ.clone().slerp(q, 1 - Math.pow(1 - u, 3)); }
        }
        inset = phase !== 'intro' && !(phase === 'snapping' && (p.gapE || 0) >= 0.5); // always the cracked shape (2026-12-05, Eli), until the cracks stitch shut at the end
      } else { // done: the whole logo, no cracks; it hops a little as it stitches together
        const s = toScreen(p.slot); x = s.x; y = -s.y; q = zq(0); inset = false; z -= pocketD(T);
        const ht = typeof settleStart === 'number' ? (now - settleStart) / CONFIG.stitchHopMs : 9;
        if (ht >= 0 && ht < 2) z += CONFIG.stitchHopT * T * (ht < 1 ? Math.sin(Math.PI * ht) : 0.3 * Math.sin(Math.PI * (ht - 1)));
      }
      if (k < 1) { const f = blend.from[i], P = new THREE.Vector3(x, y, z).lerp(f.p, 1 - ke); x = P.x; y = P.y; z = P.z; q = f.q.clone().slerp(q, ke); }
      const m = show(b, inset); place(b, m, x, y, z, q); setAlpha(b, Math.max(a, Math.min((window.wrongFlash?.(p) || 0) / (CONFIG.wrongFlashAmount || 1), 1) * (CONFIG.wrongFlashOpacity ?? 1))); // the red flash shows solid, even on a faint piece
      const rimOn = !!it && !(phase === 'snapping' && !inset); // not on the whole logo (it would draw its seams)
      [b.full, b.inset].forEach(o => { if (o) o.children[0].visible = rimOn; });
    });
    if (k >= 1) blend = null;
    // the finished logo pulses: blocks and frame together, round the logo's center
    logoGroup.scale.set(logoScale, logoScale, 1); logoGroup.position.set(C.x * (1 - logoScale), -C.y * (1 - logoScale), 0);
    syncGhosts(now, look, logoScale);
    draw();
  },
  reset() { plan = null; blend = null; live = null; blocks.forEach(b => { if (b) { b.drop = null; b.liveBody = null; b.seat = null; } }); prepare(); },
  // let go on top of the other blocks: work out its fall with real physics (2026-12-04, Eli: "if it wouldnt balance, have it tilt and fall off")
  drop(p) { if (!blocks[p.id]) return false; const { frames, hits, slides } = dropSim(p); blocks[p.id].drop = { frames, hits, slides, hit: 0, t0: performance.now() }; return true; },
  // let go while blocks ride on it: it joins their live physics (falls, and they with it) instead of its own worked-out drop. true if so
  predictLanding(p) { // where and when a piece just let go will first touch down (the drop worked out ahead, the others held where they lie): { ms, x, y, angle } in logo units, or null (2026-12-14, Eli: the red flash and its sound right on the hit)
    try { provisionalFlip(p); const { S } = units(), r = dropSim(p, 0, true), h = r.hits[0]; if (!h) return null; const fi = h[0], F = r.frames, q = new CANNON.Quaternion(F[fi * 7 + 3], F[fi * 7 + 4], F[fi * 7 + 5], F[fi * 7 + 6]), ax = q.vmult(new CANNON.Vec3(1, 0, 0)), L = toLogo(F[fi * 7] * S, -F[fi * 7 + 1] * S);
      return { ms: fi * FRAME_MS, x: L.x, y: L.y, angle: -Math.atan2(ax.y, ax.x) }; } catch (e) { return null; }
  },
  released(p) { // let go. Into its slot: it drops in on its own (and is solid there from then on); anywhere else: it falls for real. true: falling for real
    if (p.clicked) { const bb = blocks[p.id], { T } = units(); if (bb) { bb.h = -pocketD(T); bb.vh = 0; bb.tx = bb.ty = bb.tvx = bb.tvy = 0; } } // into its slot: straight down into place the instant it's let go, no gentle fall (2026-12-06, Eli)
    if (!live || !live.held || live.held.p !== p) return false;
    const hb = live.held.body, b = blocks[p.id], { S, T } = units();
    // it can land on any of them now
    live.dyn.forEach(d => { d.body.collisionFilterMask = -1; d.off = false; blocks[d.p.id].liveOff = false; });
    if (p.clicked) {
      live.world.removeBody(hb);
      const o = new CANNON.Body({ mass: 0, material: live.bm }); addShapes(o, p);
      const s = toScreen(p.slot); o.position.set(s.x / S, -s.y / S, (T / 2 - pocketD(T)) / S); live.world.addBody(o);
      live.held = null; live.dyn.forEach(d => d.body.wakeUp()); return false;
    }
    { const m = b.full, vo = p.vibOff; if (!live.dyn.some(d => d.rider && !d.off)) hb.position.set((m.position.x - (vo ? vo.x : 0)) / S, (m.position.y + (vo ? vo.y : 0)) / S, Math.max(hb.position.z, m.position.z / S)); } // (from where it's drawn: in a quick flick the hand's body, held to liveHandMaxSpeed, lagged up to ~50 px behind, and the piece jumped back to it on the let-go. 2026-12-15, Eli: "still too much bounce back when you immediately release it")
    provisionalFlip(p); const tv = throwVel(p, hb.position.z);
    hb.type = CANNON.Body.DYNAMIC; hb.mass = 0.3; hb.updateMassProperties(); hb.linearDamping = CONFIG.stackDamping; hb.angularDamping = CONFIG.stackSpinDamping;
    hb.allowSleep = true; hb.sleepSpeedLimit = 0.08; hb.sleepTimeLimit = 0.2;
    hb.velocity.set(tv.vx, tv.vy, tv.vz); hb.angularVelocity.set(tv.wx, tv.wy, tv.wz); if (tv.vx || tv.vy) { hb.material = live.tm; hb.linearDamping = 0.05; hb.angularDamping = 0.1; } // thrown (see throwVel; sliding on the thrown material till it slows)
    const ax = hb.quaternion.vmult(new CANNON.Vec3(1, 0, 0)); hb.quaternion.setFromAxisAngle(new CANNON.Vec3(0, 0, 1), Math.atan2(ax.y, ax.x));
    hb.wakeUp(); b.drop = null; b.liveBody = hb; live.dyn.push({ p, body: hb, lastHit: -1e9, lastTouch: 0, off: false, dropped: true, thrown: !!(tv.vx || tv.vy) }); live.held = null; return true; // (thrown: not held to liveMaxSpeed till it slows, as in the opening throw)
  },
  // where a dropped block is (logo units, page angle) while its fall plays and after: null when it isn't one. Comes to rest flat: handed back (done, flat)
  dropPose(p) {
    const b = blocks[p.id]; if (b && b.liveBody) { const o = b.liveBody, { S } = units(), ax = o.quaternion.vmult(new CANNON.Vec3(1, 0, 0)); return { pos: toLogo(o.position.x * S, -o.position.y * S), angle: -Math.atan2(ax.y, ax.x), done: false, flat: false, z: o.position.z * S, up: o.quaternion.vmult(new CANNON.Vec3(0, 0, 1)).z }; }
    const d = b && b.drop; if (!d) return null;
    const ms = performance.now() - d.t0, n = d.frames.length / 7, f = frameAt(d, ms), done = ms >= (n - 1) * FRAME_MS;
    while (d.hit < d.hits.length && d.hits[d.hit][0] * FRAME_MS <= ms) { const h = d.hits[d.hit++]; landSound(h[2], h[1], stackGain(h[1])); } // its landings
    const ax = new THREE.Vector3(1, 0, 0).applyQuaternion(f.q), up = new THREE.Vector3(0, 0, 1).applyQuaternion(f.q), flat = up.z > 0.995;
    // (it stays where the physics left it until picked up: in the pocket, on top of another, or leaning)
    return { pos: toLogo(f.x, -f.y), angle: -Math.atan2(ax.y, ax.x), done, flat, z: f.z, up: up.z };
  },
  // a block picked up: anything leaning on the others drops again, fresh (what held it up may be gone)
  // pulled into its slot (2026-12-04, Eli: "an animation for it sliding in as if theres like some force pushing it in"): out of the physics,
  // solid in its slot there from now on, and drawn sliding from where it lay into place, speeding up as it goes
  atBottom(p) { // down in its slot: pulled all the way in, or fallen to the pocket's floor (for the last piece in: the ending waits for this)
    const b = blocks[p.id]; if (!b) return true; if (b.seat) return false;
    const { T } = units(); return (b.h ?? 0) <= -pocketD(T) + 0.5;
  },
  seat(p, ms) {
    const b = blocks[p.id]; if (!b) return;
    if (live) {
      const k = live.dyn.findIndex(d => d.p === p);
      if (k >= 0) { live.world.removeBody(live.dyn[k].body); live.dyn.splice(k, 1); }
      const { S, T } = units(), o = new CANNON.Body({ mass: 0, material: live.bm }); addShapes(o, p);
      const s = toScreen(p.slot); o.position.set(s.x / S, -s.y / S, (T / 2 - pocketD(T)) / S); live.world.addBody(o);
      live.dyn.forEach(d => d.body.wakeUp());
    }
    b.drop = null; b.liveBody = null; b.seat = { p0: b.full.position.clone(), q0: b.full.quaternion.clone(), t0: performance.now(), ms };
  },
  standing: p => { const b = blocks[p.id]; return !!(b && !p.clicked && standing(b.full)); }, // up on its edge: the piece in hand doesn't float over it
  clearDrop(p) { const b = blocks[p.id]; if (b) { b.drop = null; b.liveBody = null; } },
  jostle(strength) { // a loud hit on the piece in hand: what sits on it gets a little knock, up and to a random side
    if (!live || !live.held) return;
    const v = CONFIG.jostleSpeed * strength;
    for (const d of live.dyn) { if (d.off) continue; const a = Math.random() * 2 * Math.PI; d.body.wakeUp(); d.body.velocity.x += Math.cos(a) * v * 0.4; d.body.velocity.y += Math.sin(a) * v * 0.4; d.body.velocity.z += v; }
  },
  fallOut(fling) { // the ending, a piece pulled out: all of them fall, the pulled one flung out of the hand the way it was pulled ({ p, ux, uy }), nothing held (2026-12-08, Eli)
    if (live) liveEnd();
    this.collapse(null, fling); liveBuild(null);
  },
  collapse(held, fling) { // the ending, a piece pulled out: the rest fall from where they hang, drifting out past the logo's edge, to land on the ground around it (2026-12-08, Eli)
    const { S } = units(), g = 9.82;
    pieces.forEach(p => {
      const b = blocks[p.id]; if (p === held || !b) return;
      b.seat = null; b.drop = null; b.liveBody = null;
      const flung = fling && fling.p === p, m = b.full, z = Math.max(m.position.z / S, 0.01), a = (flung ? Math.atan2(fling.uy, fling.ux) : Math.atan2(p.pos.y, p.pos.x)) + (Math.random() * 2 - 1) * (flung ? 0.1 : 0.25), ux = Math.cos(a), uy = Math.sin(a);
      const edge = outlineAlongRay(ux, uy) + p.bound + CONFIG.pullOutClear, need = Math.max(edge - (p.pos.x * ux + p.pos.y * uy), 0.1) * R / S; // how far out it has to go (m), along its way out (the pulled one: the way it was pulled)
      const vz = CONFIG.pullOutUp, t = (vz + Math.sqrt(vz * vz + 2 * g * z)) / g, vh = need / t * (CONFIG.pullOutPush || 1) * (1 + Math.random() * 0.3); // gets there by the time it lands
      const v = new CANNON.Vec3(ux * vh, -uy * vh, vz), sp = CONFIG.pullOutTumble, ta = Math.random() * Math.PI * 2;
      b.flyV = { v, w: new CANNON.Vec3(Math.cos(ta) * sp * (0.5 + Math.random()), Math.sin(ta) * sp * (0.5 + Math.random()), (Math.random() * 2 - 1) * sp) }; b.fallOut = true;
    });
  },
  topScreen(p, z) { // the piece's top face as drawn (or the face at height z, block-local px: -T/2 its underside), in screen px (for the glow at the end, drawn over the blocks)
    const b = blocks[p.id], m = b && (b.inset && b.inset.visible ? b.inset : b.full); if (!m || !camera || !m.userData.pts) return null;
    const { T } = units(), v = new THREE.Vector3(), h = z ?? T / 2;
    return m.userData.pts.map(q => { v.set(q.x, -q.y, h).applyMatrix4(m.matrixWorld).project(camera); return { x: (v.x + 1) / 2 * W, y: (1 - v.y) / 2 * H }; });
  },
  bottomScreen(p) { const { T } = units(); return this.topScreen(p, -T / 2); },
  groundScreen(pts, z = 0) { // page points (screen px) on the ground (or at height z px), as drawn in 3D
    if (!camera) return null; const v = new THREE.Vector3();
    return pts.map(q => { v.set(q.x, -q.y, z).project(camera); return { x: (v.x + 1) / 2 * W, y: (1 - v.y) / 2 * H }; });
  },
  trapOut: w => trapOut(w),
  pickAt(x, y) { // the piece drawn under screen point (x, y), as seen in 3D (for the ending: they're up off the page, so bigger and shifted from their flat spots)
    if (!camera || !renderer) return null;
    const nx = x / W * 2 - 1, ny = -(y / H) * 2 + 1, a = new THREE.Vector3(nx, ny, -1).unproject(camera), z = new THREE.Vector3(nx, ny, 1).unproject(camera), rc = new THREE.Raycaster(a, z.sub(a).normalize()); // (the ray through that pixel, near to far: the tilted view's camera isn't where three.js would start it)
    let best = null, bd = Infinity; // (cracked: the inset block is the one drawn)
    pieces.forEach(p => { const b = blocks[p.id], m = b && (b.full.visible ? b.full : b.inset && b.inset.visible ? b.inset : null); if (!m) return; const h = rc.intersectObject(m, false)[0]; if (h && h.distance < bd) { bd = h.distance; best = p; } });
    return best;
  },
  pickedUp(p) { // a fresh live world: everything stays exactly where it is, p is in hand
    if (live) liveEnd();
    liveBuild(p);
  },
  _sim: (p, vh) => simulate(p, { vh }), // for testing
  _throwTest: (id, svx, svy, lift = 1) => { const p = pieces.find(q => q.id === id), keep = p.sv, m = blocks[p.id].full, z0 = m.position.z; m.position.z += lift * units().T; p.sv = { x: svx, y: svy }; pickFlip(p); const turns = p._flipTurns; const r = dropSim(p); p.sv = keep; p._flipKey = null; m.position.z = z0; // (lift: let go this many block-thicknesses up, as from the hand)
    const F = r.frames, n = F.length / 7 - 1, { S } = units();
    return { turns, dist: Math.hypot(F[n * 7] - F[0], F[n * 7 + 1] - F[1]) * S / R, ms: n * FRAME_MS, hits: r.hits.length, up: new CANNON.Quaternion(F[n * 7 + 3], F[n * 7 + 4], F[n * 7 + 5], F[n * 7 + 6]).vmult(new CANNON.Vec3(0, 0, 1)).z }; }, // (testing the throw: how far, in logo units)
  _plan: () => { for (const k in why) delete why[k]; const r = makePlan(); return r ? { ms: Math.round(r.ms), fallbacks: r.fallbacks, why: { ...why } } : { failed: true, why: { ...why } }; }, // for testing: a fresh throw plan, and why throws were turned down
  _debug: () => ({ blocks, camera, THREE, simulate, makePlan, insetPoints, outlinePoints, live, scrapeOnlyOff, scrapeOnlySeen, dropShape: q => (q._dropShapeS = null, dropShape(q)), dropSim }),
};
try { build(); window.Scene3D.ok = true; prepare(); } catch (err) { console.warn('3D unavailable, using the flat pieces', err); window.Scene3D.failed = true; if (renderer) renderer.domElement.style.display = 'none'; }
