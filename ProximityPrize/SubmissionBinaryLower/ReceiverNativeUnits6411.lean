import ProximityPrize.SubmissionBinaryLower.ReceiverNativeExteriorFamily6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401ListAndMCA B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407NativeLabelAssembly B6407ZeroMiddle B6407GradedShear B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

/-- At each exterior root, at most H seeds lose the native constant. The exceptional set for
the whole monic base-field locator has cardinality at most H·deg(rho). -/
theorem native_exterior_units6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I) (native:∀ z∈S,NativeAt f z (P z) (Az z))
    (z₀:K) {p₀:K[X]} {A₀:Finset I} (base:NativeAt f z₀ p₀ A₀)
    (mid:(f.F.coeff 1).coeff 2=0)
    (r:K[X]) (mon:r.Monic)
    (roots:∀ x:L,(r.map jK).eval x=0 → ((base.D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0) :
    ∃ bad:Finset K,bad.card ≤ r.natDegree*mixed q f.F ∧
      ∀ z∈S,z∉bad → IsCoprime r (((evalZContact f.F z).coeff 1).eval (P z)) := by
  classical
  let c := (f.F.coeff 1).coeff 0
  let a := (f.F.coeff 1).coeff 4
  let E := (r.map jK).roots.toFinset
  let zeroSeeds (x:L) := S.filter fun z => ((c.map (evalRingHom z)).map jK).eval x=0
  have rn : (r.map jK)≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  have root (x:L) (hx:x∈E) : (r.map jK).eval x=0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  have cnt (x:L) (hx:x∈E) : (zeroSeeds x).card ≤ mixed q f.F := by
    by_contra! large
    have short (n:ℕ) : (c.coeff n).natDegree<(zeroSeeds x).card :=
      (coefficient_mixed_height f.F q _ 1 0 n le_rfl).trans_lt large
    have ev (z:K) (hz:z∈zeroSeeds x) : X-C x∣(c.map (evalRingHom z)).map jK :=
      dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
    have div := divisor_interpolate jK c (X-C x) (zeroSeeds x) short ev z₀
    apply (roots x (root x hx)).1
    rw [NativeAt.constant_specialization6411 base]
    exact dvd_iff_isRoot.mp div
  let bad:=E.biUnion zeroSeeds
  have price : bad.card ≤ r.natDegree*mixed q f.F := by
    have n := Finset.card_biUnion_le (s:=E) (t:=zeroSeeds)
    have le := Finset.sum_le_sum cnt
    have rc : E.card ≤ r.natDegree := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [natDegree_map]))
    exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) rc))
  refine ⟨bad,price,?_⟩
  intro z hz good
  let nz:=native z hz
  have mid' : nz.D.gj 1=0 := by rw [nz.middle_specialization,mid,Polynomial.map_zero]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
  intro x
  simp only [aeval_def,eval₂_eq_eval_map]
  by_cases hx:(r.map jK).eval x=0
  · right
    have xmem:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx)
    have cc : ((c.map (evalRingHom z)).map jK).eval x≠0 := by
      intro zz
      exact good (Finset.mem_biUnion.mpr ⟨x,xmem,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
    have ax : ((nz.D.gj 2).map jK).eval x=0 := by
      rw [nz.leading_specialization,←spatial_eval_seed6411, (roots x hx).2,eval_zero]
    have eq : nz.D.f1=(evalZContact f.F z).coeff 1 := by
      rw [←nz.contact]
      unfold KerD45Data.f1
      rfl
    rw [←eq,native_zero_middle_slope nz.D mid',eval_add,eval_mul,eval_C,eval_C,
      Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
      NativeAt.constant_specialization6411 nz]
    exact cc
  · exact Or.inl hx

#print axioms native_exterior_units6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
