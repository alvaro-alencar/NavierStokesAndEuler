import NavierStokes.ComparatorSolution
import NavierStokes.SmoothFamilyTorusInverse
import NavierStokes.ActualCyclePreservation
import NavierStokes.ActualCycleResidualBounds
import NavierStokes.R3.PressureFlux

/-!
Independent inspection entry point, outside the upstream library globs.
Run: lake env lean audit/ProofAudit.lean
The checks report types and transitive axioms; they are not a substitute for
the independent Comparator check against the unchanged challenge.
-/

set_option pp.universes false

-- NS-001: paper Lemma 8.6, actual Fourier multiplier and loss.
#check NavierStokes.TorusInverse.norm_multiplier_le
#check NavierStokes.SmoothFourierData.summable_weight_inv_four
#check NavierStokes.SmoothFamilyTorusInverse.applyMultiplier_finiteJets
#check NavierStokes.SmoothFamilyTorusInverse.inverse_finiteJets
#print axioms NavierStokes.SmoothFamilyTorusInverse.inverse_finiteJets

-- NS-002: paper Eq. 10.19, local pressure pairing and uniform flux.
#check NavierStokesR3.PressureFlux.canonicalCutoffFlux_bound
#check NavierStokesR3.PressureFlux.exists_uniform_actual_pressure_flux_bound
#print axioms NavierStokesR3.PressureFlux.exists_uniform_actual_pressure_flux_bound

-- NS-003: distinguish the arithmetic ledger from the analytic induction.
#check NavierStokes.ActualIterationLedger.all_cycle_margins
#check NavierStokes.ActualCyclePreservation.next_runInvariant
#check NavierStokes.ActualCyclePreservation.state_runInvariant
#check NavierStokes.ActualCycleResidualBounds.Invariant.native_residual
#print axioms NavierStokes.ActualCyclePreservation.state_runInvariant

-- Original Clay targets: no restatement or replacement.
#check NavierStokes.Comparator.navier_stokes_breakdown_R3
#check NavierStokes.Comparator.navier_stokes_breakdown_periodic
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_R3
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_periodic
