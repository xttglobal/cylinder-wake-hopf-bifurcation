# Historical records

These files are the records of the first release, kept for provenance only. No program reads them, and the index `../verified/PINS.sha256` does not list them.

Every record that the joint replay reads was regenerated with the programs of this release, after the floating-point checks of Appendix A of the paper were added to every compiled program that accepts a result. Each file here is a byte-for-byte copy of the version it replaces, at the same path relative to the folder above. The [register](register.tsv) gives, for each path, the SHA-256 of that copy and of the regenerated record.

No verdict changed. The guide `../../REPLAY.md`, section "Records of this release", lists the differences beyond timings, memory, temporary folder names and the digests of changed files.
