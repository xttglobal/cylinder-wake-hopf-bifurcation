# Programs, inputs and records

This folder holds the programs, the stored inputs and the records of
the computations in the paper *A Hopf bifurcation in the wake of a
circular cylinder*. Start with `../REPLAY.md`, which lists for each
computation of the paper the verified program, its inputs, the command,
the record and its decisive lines.

* `verified/`: the steady residual programs, the joint replay
  `verify.py`, its index `PINS.sha256` and the controls.
* `certificates/linear`, `certificates/exterior`,
  `certificates/oscillation`: the energy, source and mean computations,
  the exterior kernel and observation computations, and the spectral
  and response computations, each with its own guide.
* `RECORDS.md`: the records that are transcriptions of earlier reports.
* `historical/`: the released versions of the records that were
  regenerated for this release, kept for provenance; no program reads them.
* `SHA256SUMS`: the digests of the 20 input files that `verified/inputs.py`
  and the joint replay read: 18 arrays of the data deposit and the two
  kernel tables `certificates/exterior/far3/htab.bin` and `k2tab.bin`,
  which are in this repository.

The 46 input arrays (1.44 GB) are not included. They are in a separate
data deposit (link to be added); their SHA-256 digests are listed in
`../data-arrays.sha256`.
