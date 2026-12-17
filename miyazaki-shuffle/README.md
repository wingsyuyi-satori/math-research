# The shuffle equation on primitive Pythagorean triples

In `lean/`, run `lake exe cache get` then `lake env python replay.py` to check the local reduction through Slots. For the classification, check out openai/math at d8a83e95f2784780115951f4e26343f0de305676 and run `lake env python replay.py --oai /absolute/path/to/math/lean`. The script checks the imported OAI source hashes and compiles [Result](lean/Result.lean) with the Beal theorem.

**Conditional result.** [SingleSlot](lean/Slots.lean) remains an explicit spectral hypothesis. Its derivation from Tian, Hu and Lian is a paper argument. The axiom report does not remove theorem hypotheses.

OpenAI Codex developed the arguments and Lean proofs.
