import SemArb.Realization.SparseSemantics
import SemArb.Realization.GrowthSemantics

/-! Soundness of the extracted sparse nonlinear-growth admission path. The finite sparse
portfolio has the same after-cost objective, real projected credal domain and universal
adverse-mixture tangent bound as its proof-only dense interpretation. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCash
open SemArb.Realization.GrowthAdverse SemArb.Realization.Logarithm
open SemArb.Realization.GrowthCertificate

private theorem matrix_row_length (a : Slice (alloc.vec.Vec num.Q)) (m n i : Nat)
    (h : MatrixShape a m n) (hi : i < a.val.length) : (rowAt a i).val.length = n := by
  have hr := h.2 _ (List.getElem_mem hi)
  simpa [rowAt, hi, alloc.vec.Vec.deref] using hr

private theorem matrix_row_wf (a : Slice (alloc.vec.Vec num.Q)) (B i : Nat)
    (h : MatrixWF a B) (hi : i < a.val.length) : SliceWF (rowAt a i) B := by
  have hr := h _ (List.getElem_mem hi)
  simpa [rowAt, hi] using hr

theorem check_sparse_growth_evidence (p : sparse.SparseGrowthProblem)
    (w : growth_certificate.GrowthCertificate) (liftColumns B : Nat) (s : GrowthBudget)
    (shape : GrowthShape (denseProblem p) w liftColumns) (wf : GrowthWF (denseProblem p) w B)
    (resources : GrowthResources (denseProblem p) w liftColumns B s)
    (sparseWF : SparseWF p.portfolio_a B)
    (sparseColumns : p.portfolio_a.columns.val = w.candidate.val.length)
    (sparseIndex : p.portfolio_a.coefficients.val.length < Usize.max)
    (sparsePrimalCap : 2 * (p.portfolio_a.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (sparseDualCap : 2 * (p.portfolio_a.coefficients.val.length * (2 * s.portfolioCost + 1) +
      2 * s.portfolioCost) + 4 < Usize.max) :
    sparse.check_sparse_growth p w ⦃ verdict => EstablishedClaim verdict
      (fun checked => Nonempty (GrowthEvidence (denseProblem p) w checked liftColumns B s)) ⦄ := by
  have hn := resources.outcomes
  have hj := resources.quantities
  have hh := resources.credalRows
  have hm := resources.portfolioRows
  have hv := resources.liftDimension
  have ht := resources.laws
  have hpa : p.portfolio_a.rows.val = p.portfolio_b.val.length := by
    have h := shape.portfolio.1
    simpa [denseProblem, matrixSlice, denseMatrix, alloc.vec.Vec.deref] using h
  have hca := shape.credal.1
  have hproj := shape.projection.1
  simp only [matrixSlice_val] at hca hproj
  have href := shape.reference
  have hmix := shape.mixture
  have hpd := shape.probabilityDual
  have hqd := shape.portfolioDual
  have hcont := shape.cash.continuation
  have hBC : B ≤ s.candidateInput := by have := resources.candidateInput; omega
  have hBT : B ≤ s.tangentInput := by have := resources.tangentCash; omega
  have hn0 : alloc.vec.Vec.len p.base_cash ≠ 0#usize := by
    intro h
    have : p.base_cash.val.length = 0 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val h
    exact (Nat.ne_of_gt shape.cash.nonempty) this
  have hj0 : alloc.vec.Vec.len w.candidate ≠ 0#usize := by
    intro h
    have : w.candidate.val.length = 0 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val h
    exact (Nat.ne_of_gt shape.candidateNonempty) this
  have hreference : alloc.vec.Vec.len w.reference = alloc.vec.Vec.len p.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using href)
  have hprojection : alloc.vec.Vec.len p.credal.projection = alloc.vec.Vec.len p.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hproj)
  have hmixture : alloc.vec.Vec.len w.mixture = alloc.vec.Vec.len w.adverse_lifts :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hmix)
  unfold sparse.check_sparse_growth
  simp only [hn0, hj0, ↓reduceIte]
  apply WP.spec_bind (alloc.vec.Vec.is_empty.spec w.adverse_lifts)
  intro empty hempty
  have he : empty = false := by
    cases empty
    · rfl
    · have hzero : w.adverse_lifts.val.length = 0 := by
        have := Eq.mp hempty (show (true = true) from rfl)
        simpa [alloc.vec.Vec.length] using this
      exact False.elim ((Nat.ne_of_gt shape.liftsNonempty) hzero)
  rw [he]
  simp only [Bool.false_eq_true, ↓reduceIte, hreference, hprojection, hmixture, bne_self_eq_false]
  apply WP.spec_bind (q_is_negative_spec w.maximum_gap wf.maximumGap)
  intro negative hnegative
  by_cases hneg : negative = true
  · rw [ite_eq_left hneg]
    simp [EstablishedClaim]
  · rw [ite_eq_right hneg]
    have hzero : 0 < p.credal.projection.val.length := by
      have := shape.cash.nonempty
      simpa [hproj] using this
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec p.credal.projection 0#usize
      (by simpa [alloc.vec.Vec.length] using hzero))]
    simp only [ok_bind]
    let width := alloc.vec.Vec.len (p.credal.projection.val[0]'hzero)
    have hwidth : width.val = liftColumns := by
      simpa [width, alloc.vec.Vec.len] using shape.projection.2 _ (by simp)
    have hwidth0 : width ≠ 0#usize := by
      intro h
      have : width.val = 0 := by simpa using congrArg UScalar.val h
      have := shape.columnsNonempty
      omega
    change (if width = 0#usize then _ else _) ⦃ _ ⦄
    rw [ite_eq_right hwidth0]
    apply WP.spec_bind (probability_law_spec (vecSlice w.mixture) B wf.mixture
      (by simpa [hmix] using ht) (by simpa [hmix] using resources.mixtureProbabilityCap))
    intro mixtureAccepted hmixtureAccepted
    by_cases hma : mixtureAccepted = true
    · rw [ite_eq_left hma]
      have hmixtureProbability := hmixtureAccepted.mp hma
      apply WP.spec_bind (check_sparse_primal_spec p.portfolio_a (vecSlice p.portfolio_b)
        (vecSlice w.candidate) B (by simpa using hpa.symm) (by simpa using sparseColumns.symm)
        sparseWF wf.portfolioB wf.candidate sparseIndex
        (by simpa [hpa] using hm) (by simpa [sparseColumns] using hj) sparsePrimalCap)
      intro primal hprimal
      cases primal with
      | Refuted kind loc violation => simp [EstablishedClaim]
      | Rejected reason => simp [EstablishedClaim]
      | Established checkedPrimal =>
        obtain ⟨_, hstructure, hnonnegative, hprimal⟩ := hprimal
        have hcandidatePrimal : Nonnegative (vecSlice w.candidate) ∧
            RowEquations (matrixSlice (denseMatrix p.portfolio_a)) (vecSlice p.portfolio_b)
              (vecSlice w.candidate) :=
          ⟨hnonnegative, sparse_primal_dense p.portfolio_a _ _ (by simpa using hpa.symm) hstructure hprimal⟩
        rw [after_cost_affine_eq]
        apply WP.spec_bind (after_cost_affine_spec (denseProblem p) (alloc.vec.Vec.len w.candidate) B
          shape.cash wf.cash hn hj resources.cashCap)
        intro affine haffine
        cases affine with
        | None => exact False.elim haffine
        | Some affine =>
          rcases affine with ⟨base, exposure⟩
          rcases haffine with ⟨hbase, hexposure⟩
          dsimp only
          have hbaseLen := hbase.1
          have hexposureLen := hexposure.1
          have hexposureShape := matrixResult_shape exposure _ _ _ _ hexposure
          have hexposureWF := matrixResult_wf exposure _ _ _ _ hexposure
          apply WP.spec_bind (matrix_vector_spec (matrixSlice exposure) (vecSlice w.candidate)
            (3 * B + 1) (by simpa [hexposureLen, alloc.vec.Vec.len] using hexposureShape) hexposureWF
            (sliceWF_mono _ wf.candidate (by omega)) (by simpa [hexposureLen] using hn) (by simpa using hj)
            (by simpa using resources.contributionCap))
          intro contributionOption hcontribution
          cases contributionOption with
          | None => exact False.elim hcontribution
          | Some contribution =>
            have hcontributionLen : contribution.val.length = p.base_cash.val.length := by
              simpa [hexposureLen] using hcontribution.1
            have hcontribution' : VectorResult contribution p.base_cash.val.length
                (fun i => dot (rowAt (matrixSlice exposure) i) (vecSlice w.candidate))
                (w.candidate.val.length * (2 * (3 * B + 1) + 1)) := by
              simpa [hexposureLen] using hcontribution
            apply WP.spec_bind (candidate_logs_spec (vecSlice base) (vecSlice contribution)
              (vecSlice w.reference) (vecSlice p.continuation) w.log_terms s.candidateInput s.logarithm
              (by simpa [hbaseLen] using hcontributionLen) (by simpa [hbaseLen] using href)
              (by simpa [hbaseLen] using hcont)
              (sliceWF_mono _ hbase.2.1 resources.candidateInput)
              (sliceWF_mono _ hcontribution'.2.1 resources.contribution)
              (sliceWF_mono _ wf.reference hBC) (sliceWF_mono _ wf.continuation hBC)
              (by simpa [hbaseLen] using hn) resources.logOutput resources.candidateCap resources.logarithmCap)
            intro logs hlogs
            cases logs with
            | Refuted kind loc violation => simp [EstablishedClaim]
            | Rejected reason => simp [EstablishedClaim]
            | Established logs =>
              rcases logs with ⟨candidateWealth, lowerValues, referenceUpper⟩
              have hcandidates : CandidateVectors (vecSlice base) (vecSlice contribution)
                  (vecSlice w.reference) (vecSlice p.continuation) p.base_cash.val.length
                  s.candidateInput s.logarithm (candidateWealth, lowerValues, referenceUpper) := by
                simpa [EstablishedClaim, hbaseLen] using hlogs
              dsimp only
              have hlowerLen : lowerValues.val.length = p.base_cash.val.length := hcandidates.2.1.1
              have hupperLen : referenceUpper.val.length = p.base_cash.val.length := hcandidates.2.2.1.1
              apply WP.spec_bind (transpose_vector_spec (matrixSlice p.credal.projection)
                (vecSlice lowerValues) width (s.logarithm + s.candidateInput + 1)
                (by simpa [hlowerLen, hwidth] using shape.projection)
                (matrixWF_mono _ wf.projection resources.probabilityCostInput) hcandidates.2.1.2.1
                (by simpa [hproj] using hn) (by simpa [hwidth] using hv)
                (by simpa [hproj] using resources.probabilityCostCap))
              intro probabilityCostOption hprobabilityCost
              cases probabilityCostOption with
              | None => exact False.elim hprobabilityCost
              | Some probabilityCost =>
                have hprobabilityCost' : VectorResult probabilityCost liftColumns
                    (columnDot (matrixSlice p.credal.projection) (vecSlice lowerValues)) s.probabilityCost :=
                  vectorResult_mono _ _ _ (by simpa [hwidth] using hprobabilityCost)
                    (by simpa [hproj] using resources.probabilityCost)
                have hprobabilityCostLen := hprobabilityCost'.1
                apply WP.spec_bind (check_lp_dual_spec (matrixSlice p.credal.a) (vecSlice probabilityCost)
                  (vecSlice w.probability_dual) s.probabilityCost
                  (by simpa [hpd, hprobabilityCostLen] using shape.credal)
                  (matrixWF_mono _ wf.credalA resources.probabilityCostRaw) hprobabilityCost'.2.1
                  (sliceWF_mono _ wf.probabilityDual resources.probabilityCostRaw)
                  (by simpa [hca] using hh) (by simpa [hprobabilityCostLen] using hv)
                  (by simpa [hca] using resources.probabilityDualCap))
                intro probabilityDual hprobabilityDual
                cases probabilityDual with
                | Refuted kind loc violation => simp [EstablishedClaim]
                | Rejected reason => simp [EstablishedClaim]
                | Established checkedProbability =>
                  obtain ⟨_, hprobDual⟩ := hprobabilityDual
                  apply WP.spec_bind (dot_q_spec (vecSlice p.credal.b) (vecSlice w.probability_dual) B
                    wf.credalB wf.probabilityDual (by simpa using hpd.symm) (by simpa using hh)
                    (by simpa using resources.lowerDotCap))
                  intro lowerOption hlower
                  cases lowerOption with
                  | None => exact False.elim hlower
                  | Some lower =>
                    rcases hlower with ⟨hlowerValue, hlowerWF, hlowerSize⟩
                    simp only [vecSlice_val] at hlowerSize
                    have hliftLen : ∀ i, i < (matrixSlice w.adverse_lifts).val.length →
                        (liftAt (matrixSlice w.adverse_lifts) i).val.length = liftColumns := by
                      intro i hi
                      exact matrix_row_length _ _ _ i shape.lifts hi
                    apply WP.spec_bind (check_adverse_laws_spec p.credal (matrixSlice w.adverse_lifts) B
                      (fun i hi => by simpa [hliftLen i hi] using shape.credal)
                      (fun i hi => by simpa [hliftLen i hi, hproj] using shape.projection)
                      wf.credalA wf.credalB wf.projection
                      (fun i hi => matrix_row_wf _ B i wf.lifts hi)
                      (by simpa [hca] using hh) (by simpa [hproj] using hn) (by simpa using ht)
                      (fun i hi => by simpa [hliftLen i hi] using hv)
                      (fun i hi => by simpa [hliftLen i hi] using resources.liftCap)
                      (fun i hi => by simpa [hproj, hliftLen i hi] using resources.projectedProbabilityCap))
                    intro laws hlaws
                    cases laws with
                    | Refuted kind loc violation => simp [EstablishedClaim]
                    | Rejected reason => simp [EstablishedClaim]
                    | Established adverseLaws =>
                      have hadverse : MatrixResult adverseLaws w.adverse_lifts.val.length p.base_cash.val.length
                          (fun i => projectedValue p.credal (rowAt (matrixSlice w.adverse_lifts) i))
                          s.projectedLaw := by
                        refine ⟨by simpa using hlaws.1, ?_⟩
                        intro i hi
                        have hi' : i < (matrixSlice w.adverse_lifts).val.length := by simpa using hi
                        have hrow := (hlaws.2 i hi').1
                        rw [hliftLen i hi', hproj] at hrow
                        exact vectorResult_mono _ _ _ hrow resources.projectedLaw
                      have hmembers : ∀ i, i < w.adverse_lifts.val.length →
                          FeasibleLift p.credal (rowAt (matrixSlice w.adverse_lifts) i) := by
                        intro i hi
                        exact (hlaws.2 i (by simpa using hi)).2
                      have hadverseLen := hadverse.1
                      apply WP.spec_bind (transpose_vector_spec (matrixSlice adverseLaws) (vecSlice w.mixture)
                        (alloc.vec.Vec.len p.base_cash) (s.projectedLaw + B)
                        (by simpa [hmix] using matrixResult_shape _ _ _ _ _ hadverse)
                        (matrixWF_mono _ (matrixResult_wf _ _ _ _ _ hadverse) (by omega))
                        (sliceWF_mono _ wf.mixture (by omega)) (by simpa [hadverseLen] using ht) hn
                        (by simpa [hadverseLen] using resources.adverseMixtureCap))
                      intro adverseOption hadverseMixture
                      cases adverseOption with
                      | None => exact False.elim hadverseMixture
                      | Some adverseLaw =>
                        have hadverseMixture' : VectorResult adverseLaw p.base_cash.val.length
                            (columnDot (matrixSlice adverseLaws) (vecSlice w.mixture)) s.adverseMixture :=
                          vectorResult_mono _ _ _ hadverseMixture
                            (by simpa [hadverseLen] using resources.adverseMixture)
                        have hadverseLawLen := hadverseMixture'.1
                        apply WP.spec_bind (tangent_data_spec (vecSlice base) (vecSlice w.reference)
                          (vecSlice referenceUpper) (vecSlice p.continuation) (vecSlice adverseLaw) s.tangentInput
                          (by simpa [hbaseLen] using href) (by simpa [hbaseLen] using hupperLen)
                          (by simpa [hbaseLen] using hcont) (by simpa [hbaseLen] using hadverseLawLen)
                          (sliceWF_mono _ hbase.2.1 resources.tangentCash)
                          (sliceWF_mono _ wf.reference hBT)
                          (sliceWF_mono _ hcandidates.2.2.1.2.1 resources.tangentLog)
                          (sliceWF_mono _ wf.continuation hBT)
                          (sliceWF_mono _ hadverseMixture'.2.1 resources.tangentLaw)
                          (by simpa [hbaseLen] using hcandidates.2.2.2)
                          (by simpa [hbaseLen] using hn) (by simpa [hbaseLen] using resources.tangentCap))
                        intro tangentOption htangent
                        cases tangentOption with
                        | None => exact False.elim htangent
                        | Some tangent =>
                          rcases tangent with ⟨scaledLaw, tangentConstant⟩
                          rcases htangent with ⟨hscaled, htangentWF, htangentValue, htangentSize⟩
                          dsimp only at hscaled htangentWF htangentValue htangentSize ⊢
                          have hscaledLen : scaledLaw.val.length = p.base_cash.val.length := by
                            simpa [hbaseLen] using hscaled.1
                          apply WP.spec_bind (transpose_vector_spec (matrixSlice exposure) (vecSlice scaledLaw)
                            (alloc.vec.Vec.len w.candidate) (2 * s.tangentInput)
                            (by simpa [hscaledLen] using hexposureShape)
                            (matrixWF_mono _ hexposureWF (by have := resources.tangentCash; omega))
                            hscaled.2.1 (by simpa [hexposureLen] using hn) hj
                            (by simpa [hexposureLen, ← Nat.mul_assoc] using resources.portfolioCostCap))
                          intro coefficientOption hcoefficients
                          cases coefficientOption with
                          | None => exact False.elim hcoefficients
                          | Some coefficients =>
                            have hcoefficients' : VectorResult coefficients w.candidate.val.length
                                (columnDot (matrixSlice exposure) (vecSlice scaledLaw)) s.portfolioCost :=
                              vectorResult_mono _ _ _ hcoefficients
                                (by simpa [hexposureLen, ← Nat.mul_assoc] using resources.portfolioCost)
                            have hcoefficientsLen := hcoefficients'.1
                            apply WP.spec_bind (negate_vector_spec (vecSlice coefficients) s.portfolioCost
                              hcoefficients'.2.1 (by simpa [hcoefficientsLen] using hj))
                            intro portfolioCost hportfolioCost
                            have hportfolioCost' : VectorResult portfolioCost w.candidate.val.length
                                (fun i => -absQ (coefficients.val.getD i .Zero)) s.portfolioCost := by
                              simpa [hcoefficientsLen] using hportfolioCost
                            have hportfolioCostLen := hportfolioCost'.1
                            apply WP.spec_bind (check_sparse_dual_spec p.portfolio_a (vecSlice portfolioCost)
                              (vecSlice w.portfolio_dual) s.portfolioCost
                              (by simpa [hportfolioCostLen] using sparseColumns.symm)
                              (by simpa [hqd] using hpa.symm)
                              (fun coefficient hmem => ⟨(sparseWF coefficient hmem).1,
                                le_trans (sparseWF coefficient hmem).2 resources.portfolioCostRaw⟩)
                              hportfolioCost'.2.1
                              (sliceWF_mono _ wf.portfolioDual resources.portfolioCostRaw) sparseIndex
                              (by simpa [hpa] using hm) (by simpa [sparseColumns] using hj) sparseDualCap)
                            intro portfolioDual hportfolioDual
                            cases portfolioDual with
                            | Refuted kind loc violation => simp [EstablishedClaim]
                            | Rejected reason => simp [EstablishedClaim]
                            | Established checkedPortfolio =>
                              obtain ⟨_, _, hportDualSparse⟩ := hportfolioDual
                              have hportDual := sparse_dual_dense p.portfolio_a (vecSlice portfolioCost)
                                (vecSlice w.portfolio_dual) (by simpa [hportfolioCostLen] using sparseColumns.symm)
                                hstructure hportDualSparse
                              apply WP.spec_bind (dot_q_spec (vecSlice p.portfolio_b) (vecSlice w.portfolio_dual) B
                                wf.portfolioB wf.portfolioDual (by simpa using hqd.symm) (by simpa using hm)
                                (by simpa using resources.upperDotCap))
                              intro dualValueOption hdualValue
                              cases dualValueOption with
                              | None => exact False.elim hdualValue
                              | Some dualValue =>
                                rcases hdualValue with ⟨hdualValue, hdualWF, hdualSize⟩
                                simp only [vecSlice_val] at hdualSize
                                have hfinal := resources.finalCap
                                dsimp only [denseProblem] at hfinal
                                have hmaxSize := wf.maximumGapSize
                                have htangentSize' : qLimbs tangentConstant ≤
                                    p.base_cash.val.length * (6 * s.tangentInput + 4) := by
                                  simpa [hbaseLen] using htangentSize
                                apply WP.spec_bind (q_sub_spec tangentConstant dualValue htangentWF hdualWF (by omega))
                                intro upper ⟨hupperValue, hupperWF, hupperSize⟩
                                apply WP.spec_bind (sparse_le_spec lower upper hlowerWF hupperWF (by omega))
                                intro lowerAccepted hlowerAccepted
                                by_cases hla : lowerAccepted = true
                                · rw [ite_eq_left hla]
                                  apply WP.spec_bind (q_sub_spec upper lower hupperWF hlowerWF (by omega))
                                  intro gap ⟨hgapValue, hgapWF, hgapSize⟩
                                  apply WP.spec_bind (sparse_le_spec gap w.maximum_gap hgapWF wf.maximumGap (by omega))
                                  intro gapAccepted hgapAccepted
                                  by_cases hga : gapAccepted = true
                                  · rw [ite_eq_left hga, spec_ok]
                                    refine ⟨{
                                      base := base, exposure := exposure, contribution := contribution,
                                      lowerValues := lowerValues, referenceUpper := referenceUpper,
                                      probabilityCost := probabilityCost, adverseLaws := adverseLaws,
                                      scaledLaw := scaledLaw, coefficients := coefficients, portfolioCost := portfolioCost,
                                      baseResult := hbase, exposureResult := hexposure,
                                      contributionResult := hcontribution', candidates := hcandidates,
                                      candidatePrimal := hcandidatePrimal, probabilityCostResult := hprobabilityCost',
                                      probabilityDual := hprobDual, lowerValue := hlowerValue,
                                      adverseLawsResult := hadverse, adverseMembers := hmembers,
                                      mixtureProbability := hmixtureProbability, adverseMixtureResult := hadverseMixture',
                                      scaledLawResult := by simpa [hbaseLen] using hscaled,
                                      coefficientResult := hcoefficients', portfolioCostResult := hportfolioCost',
                                      portfolioDual := hportDual,
                                      upperValue := by
                                        change absQ upper = _
                                        rw [hupperValue, htangentValue, hdualValue]
                                        simp only [vecSlice_val,
                                          (show base.val.length = p.base_cash.val.length from hbaseLen)],
                                      lowerWF := hlowerWF, upperWF := hupperWF, gapWF := hgapWF,
                                      gapValue := hgapValue, weakDuality := hlowerAccepted.mp hla,
                                      gapBound := hgapAccepted.mp hga }⟩
                                  · rw [ite_eq_right hga]
                                    simp [EstablishedClaim]
                                · rw [ite_eq_right hla]
                                  simp [EstablishedClaim]
    · rw [ite_eq_right hma]
      simp [EstablishedClaim]

/-- The actual extracted verifier returns bounds on the supplied after-cost economic problem.
Every real probability law in its declared projection is covered, and every supplied outcome
row remains a hard positivity obligation even when its probability is zero. -/
theorem check_sparse_growth_sound (p : sparse.SparseGrowthProblem)
    (w : growth_certificate.GrowthCertificate) (liftColumns B : Nat) (s : GrowthBudget)
    (shape : GrowthShape (denseProblem p) w liftColumns) (wf : GrowthWF (denseProblem p) w B)
    (resources : GrowthResources (denseProblem p) w liftColumns B s)
    (sparseWF : SparseWF p.portfolio_a B)
    (sparseColumns : p.portfolio_a.columns.val = w.candidate.val.length)
    (sparseIndex : p.portfolio_a.coefficients.val.length < Usize.max)
    (sparsePrimalCap : 2 * (p.portfolio_a.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (sparseDualCap : 2 * (p.portfolio_a.coefficients.val.length * (2 * s.portfolioCost + 1) +
      2 * s.portfolioCost) + 4 < Usize.max) :
    sparse.check_sparse_growth p w ⦃ verdict => EstablishedClaim verdict
      (fun checked => GrowthSemantics.GrowthEconomics (denseProblem p) w checked liftColumns) ⦄ := by
  refine spec_mono (check_sparse_growth_evidence p w liftColumns B s shape wf resources sparseWF sparseColumns
    sparseIndex sparsePrimalCap sparseDualCap) ?_
  intro verdict h
  cases verdict with
  | Established checked =>
    obtain ⟨evidence⟩ := h
    exact GrowthSemantics.growth_evidence_sound (denseProblem p) w checked liftColumns B s shape evidence
  | Refuted kind loc violation => trivial
  | Rejected reason => trivial

end SemArb.Realization.Sparse
