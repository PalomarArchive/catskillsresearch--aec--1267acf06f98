### Section 9 CubeScheme marks (Dec 8)

`CubeScheme` now carries a `markData : DistinguishedData W` field — the scheme's *specified*
marks (aec.tex 3624: "schemes whose arrows are componentwise strong system embeddings,
preserving the specified distinguished data"). `CubeScheme.IsMarked.arrows` was the vacuous
`∃ D, Section8Arrows C.W D` ("some data that happens to work"); it is now
`Section8Arrows C.W C.markData` for that specified field. The `0`-cube sets
`markData := DistinguishedData.none` (no marks). The increment `C_{n+1} = (C_n)^b` must supply
its axis marks `(axis A).mark`, whose preservation is exactly `Increment.arrows` — realized when
`infra_9_3_succ` (still open) builds the successor cube. Not a repair of the English proof: the
paper already specifies the distinguished data; our definition now matches rather than existentially
hiding it. Only constructor of a `CubeScheme` is `zeroCube`; re-proved. Clean build, no status change.
