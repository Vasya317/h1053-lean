export const coordinates = ["B0", "u", "p", "s"];
export const witnessId = (path) => path.split("/").at(-1).replace(/\.json$/, "");

export function archiveIndexes(witnessIndex, endpointIndex) {
  const witness = witnessIndex.rows;
  const endpoint = endpointIndex.rows;
  const byPath = new Map(witness.map((row) => [row.path, row]));
  const uses = new Map(witness.map((row) => [row.path, []]));
  const uniqueLists = new Set(endpoint.map((row) => JSON.stringify([...coordinates.map((key) => row[key]), row.m])));
  if (witnessIndex.archive_sha256 !== endpointIndex.archive_sha256 ||
      witness.length !== witnessIndex.rank_witnesses || byPath.size !== witness.length ||
      endpoint.length !== endpointIndex.endpoint_obligations || uniqueLists.size !== endpointIndex.unique_degree_lists ||
      endpoint.some((row) => row.edges.some(([path]) => !byPath.has(path)))) {
    throw new Error("The published indexes do not agree.");
  }
  for (const row of endpoint) {
    for (const [path, pairs] of row.edges) uses.get(path).push({ row, pairs });
  }
  return { witness, endpoint, byPath, uses, uniqueLists: uniqueLists.size };
}

export function filterIndex(indexes, filters) {
  const { index, direction, name, rank, height = "", width = "", multiplicities = "" } = filters;
  const query = name.trim().toLowerCase();
  const wantedRank = rank === "" ? null : Number(rank);
  const wantedList = multiplicities.trim().split(/[\s,]+/).filter(Boolean).map(Number);
  return indexes[index].filter((row) => {
    if (coordinates.some((key) => filters[key] !== "" && Number(filters[key]) !== row[key])) return false;
    if (index === "endpoint" && direction && row.rank_type !== direction) return false;
    if (wantedList.length &&
        (wantedList.length !== row.m.length || row.m.some((value, i) => value !== wantedList[i]))) return false;
    const records = index === "witness" ? [row] : row.edges.map(([path]) => indexes.byPath.get(path));
    return records.some((item) => (!query || witnessId(item.path).includes(query)) &&
      (wantedRank == null || item.rank === wantedRank) &&
      (!height || item.H === Number(height)) && (!width || item.D === Number(width)));
  });
}

export function replayCommand(path) {
  const match = /^(b7|b8|b9u5|b9u6)_(\d{3})$/.exec(witnessId(path));
  if (!match) throw new Error("Unrecognized witness identifier.");
  return "python -B verify_f06_transcript.py " + match[1] + " " + Number(match[2]);
}
