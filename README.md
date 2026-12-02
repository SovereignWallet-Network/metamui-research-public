# MetaMUI research artifacts

Public artifacts of research papers about MetaMUI, a DID-native ledger with post-quantum signatures. Each paper has its own directory. The repository holds what a reader needs to check a paper's formal claims; the implementation's source code is not part of it.

## Contents

| Paper | Directory | What is here |
|---|---|---|
| S. Yun and B. Krishnamachari, *Identity-Bound Shareholder Voting with Portable Tally Certificates and a Model of Bound Execution* (manuscript, version 2.4, December 2026) | [`voting/`](voting/) | Lean 4 development for the paper's theorems: [`voting/lean/`](voting/lean/); audit reports: [`voting/audit/`](voting/audit/); proof atlas linking each result to its Lean statement and proof: [`voting/atlas/`](voting/atlas/) |

## Checking the Lean proofs

Each Lean project pins its own toolchain in `lean-toolchain` and builds with Lake. For the voting paper:

```bash
cd voting/lean
lake build
lake env lean scripts/CheckAxioms.lean
```

The second command prints the axioms behind every result that the paper cites and behind the concrete instances that accompany them. The same two steps run in GitHub Actions on every push ([workflow](.github/workflows/voting-lean.yml)).

The correspondence between the paper's results and the Lean declarations, and what the model does and does not cover, are in [`voting/lean/README.md`](voting/lean/README.md).

## Scope and limitations

- The Lean developments are models of the protocols described in the papers. They are not proofs about the Rust implementation, which the papers evaluate separately by measurement.
- Cryptographic assumptions (signature unforgeability, binding inclusion proofs) and the ledger's finality rule enter the models as hypotheses. Each project's README lists them.

## Use of AI tools

The Lean proofs are AI-assisted: large language model tools were used to help write and check them and to prepare this repository. Every theorem is checked by the Lean kernel. The authors of each paper take responsibility for its statements and for their correspondence with the paper.

## License

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
