// A fast drop-in for makefun-diff 1.0.0.
//
// Idea: lines repeat heavily, so intern every distinct line to a small
// integer once (one shared map for both texts) and run Myers' greedy search
// over integer ids in typed arrays. The search keeps, per edit depth d and
// diagonal k, the furthest old-text position reached, under exactly the
// reference rule: a deletion wins a tie, no diagonal is pruned, a move never
// passes either text's end, and every snake runs as far as equal lines go.
// The furthest position of every depth is kept as a trace, and the winning
// path is walked back from the end, re-deriving each step's kind from the
// trace, so the script is the same one the reference's linked path lists
// give. The patch is then rendered under the same hunk rule (3 lines of
// context, runs at most 6 kept lines apart share a hunk).

const KEEP = 0;
const DEL = 1;
const INS = 2;
const CONTEXT = 3;

/** Split a text into lines (cut after every "\n", a last bare line counts) and intern each. */
function splitIntern(text, ids, map, byId) {
  let start = 0;
  const len = text.length;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl < 0) {
      if (start < len) {
        const line = text.slice(start);
        let id = map.get(line);
        if (id === undefined) { id = byId.length; map.set(line, id); byId.push(line); }
        ids.push(id);
      }
      return;
    }
    const line = text.slice(start, nl + 1);
    let id = map.get(line);
    if (id === undefined) { id = byId.length; map.set(line, id); byId.push(line); }
    ids.push(id);
    start = nl + 1;
    if (start === len) return;
  }
}

/** One patch line: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const byId = [];
  const aList = [];
  const bList = [];
  splitIntern(input.old, aList, map, byId);
  splitIntern(input.new, bList, map, byId);
  const a = Int32Array.from(aList);
  const b = Int32Array.from(bList);
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const N = n - prefix - suffix;
  const M = m - prefix - suffix;
  const aOff = prefix;
  const bOff = prefix;

  // ---- Myers' greedy search over the trimmed middle, with a trace ----
  // trace[d] is an Int32Array of the furthest old-text position reached on
  // each diagonal k of depth d (index (k + d) / 2; only the d + 1 live
  // diagonals are stored), or -1 where no path lives.
  // The middle is viewed through padded copies: a -1 past the old end and a
  // -2 past the new end, so a snake stops by mismatch alone (ids are >= 0)
  // and the hot loop needs no bounds checks.
  const ar = new Int32Array(N + 1);
  ar.set(a.subarray(aOff, aOff + N));
  ar[N] = -1;
  const br = new Int32Array(M + 1);
  br.set(b.subarray(bOff, bOff + M));
  br[M] = -2;
  const trace = [];
  let x = 0;
  let y = 0;
  while (ar[x] === br[y]) { x++; y++; }
  const v0 = new Int32Array(1);
  v0[0] = x;
  trace.push(v0);
  let D = 0;
  let kFinal = 0;
  if (x !== N || y !== M) {
    let found = false;
    for (let d = 1; d <= N + M && !found; d++) {
      const prev = trace[d - 1];
      const cur = new Int32Array(d + 1);
      for (let k = -d, j = 0; j <= d; k += 2, j++) {
        let xx;
        if (j === 0) {
          // Only the insertion's path can reach here.
          const add = prev[0];
          if (add === -1 || add - k - 1 >= M) { cur[j] = -1; continue; }
          xx = add;
        } else if (j === d) {
          // Only the deletion's path can reach here.
          const rem = prev[j - 1];
          if (rem === -1 || rem >= N) { cur[j] = -1; continue; }
          xx = rem + 1;
        } else {
          const rem = prev[j - 1];
          const add = prev[j];
          const canRemove = rem !== -1 && rem < N;
          const canAdd = add !== -1 && add - k - 1 < M;
          if (canRemove && (!canAdd || rem + 1 >= add)) xx = rem + 1;
          else if (canAdd) xx = add;
          else { cur[j] = -1; continue; }
        }
        let yy = xx - k;
        while (ar[xx] === br[yy]) { xx++; yy++; }
        cur[j] = xx;
        if (xx === N && yy === M) { D = d; kFinal = k; found = true; break; }
      }
      trace.push(cur);
    }
    if (!found) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // ---- Walk the winning path back, re-deriving each step from the trace ----
  // ops collects the middle script backwards: keeps, then the edit step.
  const ops = [];
  let cx = N;
  let ck = kFinal;
  for (let d = D; d >= 1; d--) {
    const prev = trace[d - 1];
    const rem = ck === -d ? -1 : prev[(ck + d - 2) / 2];
    const add = ck === d ? -1 : prev[(ck + d) / 2];
    const canRemove = rem !== -1 && rem < N;
    const canAdd = add !== -1 && add - (ck + 1) < M;
    let kind;
    let px;
    let pk;
    if (canRemove && (!canAdd || rem + 1 >= add)) { kind = DEL; pk = ck - 1; px = rem; }
    else { kind = INS; pk = ck + 1; px = add; }
    if (px === -1) throw new Error('makefun-diff: the search ended without reaching both ends');
    const xe = kind === DEL ? px + 1 : px;
    for (let i = cx - 1; i >= xe; i--) ops.push(KEEP);
    ops.push(kind);
    cx = px;
    ck = pk;
  }
  for (let i = cx - 1; i >= 0; i--) ops.push(KEEP);
  ops.reverse();

  // ---- Merge the middle script with the trimmed prefix and suffix ----
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (let i = 0; i < ops.length; i++) pushRun(ops[i], 1);
  pushRun(KEEP, suffix);

  // ---- The change runs, then the hunks, then the patch text ----
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const kind = runs[i][0];
    const count = runs[i][1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DEL) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks[hunks.length - 1];
    const prevC = h !== undefined ? h[h.length - 1] : undefined;
    if (prevC !== undefined && c.o - (prevC.o + prevC.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(written('=', byId[a[at]]));
      for (let j = 0; j < c.dels; j++) out.push(written('-', byId[a[c.o + j]]));
      for (let j = 0; j < c.ins; j++) out.push(written('+', byId[b[c.p + j]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', byId[a[at]]));
  }
  return out.join('');
}
