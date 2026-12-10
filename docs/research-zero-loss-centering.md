# Zero-loss torus centering (candidate)

Starting point: merged PR #4, 4b56cc183a0e4e1971463c4e5efa72dd42e498bc. The normalized mean on a torus can be expressed as successive averages of translations in the two coordinate directions. Translation has derivative identity, so on each slow fiber the complete Fréchet derivative tensor commutes with the average. The normalized average has norm at most 1; subtracting it costs at most a factor of 2 and no derivative orders.

For a smooth periodic f with uniform fiber bound C at order j, the candidate is ||D^j(f - mean f)|| <= 2C, with exactly the same slow fiber and derivative order. This uses classical differentiation under compact integrals and does not assert novelty of that technique.

The isolated Lean file proposes this bound, transports it to the radial strip and a fixed slow fiber, and eliminates +4 from the real exact alias and the mass-zero total integral estimates, giving m + 3p. The physical/local/moving propagation and the separate-reference independent replay remain future verification tasks. The next direct-power target m + 2p + 1 is not proved by this patch.

Status: candidate awaiting strict Lean and axiom verification. Production code and main are unchanged. No new mathematical priority or optimality is asserted.
