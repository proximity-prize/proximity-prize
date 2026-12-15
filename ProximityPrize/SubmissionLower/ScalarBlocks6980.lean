import ProximityPrize.SubmissionLower.Port80_07
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower

/-!
# Descent of the scalar donor at agreement 179633

The order filtration and the boost are over the rational function field.
Take coordinates for this entire coefficient field over its pth powers.
The same nonzero coordinate works at every close message.

Adapted from our ScalarBlocks6979 and the grade-127 calculation in
r2wholek01 §3. The Frobenius coordinate lemmas are those of
Koala6978.Jet4.AlgGeo, from SinatrasC and the earlier contributors to
SubmissionLower at 26c6d07.
-/

namespace Koala6980.Join01
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped BigOperators
open i4 (FX K Node p close)
open Part07 (Jets A shift InFrobeniusIdeal)
open Koala6978.Jet4.AlgGeo (frobeniusIdeal pow_mem_frobeniusIdeal
  FrobSpace frobCoord coeff_frobCoord remToFinsupp remToFinsupp_apply
  mem_frobeniusIdeal_of_forall_frobCoord_mem frobCoord_mem_of_mem_frobeniusIdeal)

private theorem undo_shift (x:Fin 3 → FX) (Q:Jets) :
    shift (-x) (shift x Q) = Q:=by
  have e: (shift (-x)).comp (shift x) = RingHom.id Jets:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shift]
    · intro i
      simp [shift,add_assoc]
  exact DFunLike.congr_fun e Q

/-- Pull the translated monomial criterion back to the Frobenius power
of the kernel of evaluation at the original point. -/
theorem mem_point_power {x:Fin 3 → FX} {Q:Jets} (h:InFrobeniusIdeal Q x) :
    Q ∈ frobeniusIdeal (RingHom.ker (MvPolynomial.eval x)) (p ^ 1):=by
  classical
  let I:=RingHom.ker (MvPolynomial.eval x)
  have key (i:Fin 3):shift (-x) (MvPolynomial.X i) ∈ I:=by
    apply RingHom.mem_ker.mpr
    simp [shift]
  have hm:shift (-x) (shift x Q) ∈ frobeniusIdeal I p:=by
    rw [MvPolynomial.as_sum (shift x Q),map_sum]
    refine Ideal.sum_mem _ ?_
    intro m hmem
    obtain ⟨i,hi⟩:=h m hmem
    have hle:Finsupp.single i p ≤ m:=Finsupp.single_le_iff.mpr hi
    have fac (a:FX):monomial m a =
        monomial (m - Finsupp.single i p) a * MvPolynomial.X i ^ p:=by
      rw [← monomial_add_single,tsub_add_cancel_of_le hle]
    rw [fac,map_mul,map_pow]
    exact Ideal.mul_mem_left _ _ (pow_mem_frobeniusIdeal (key i) p)
  rw [undo_shift] at hm
  rw [pow_one]
  exact hm

local instance prime_char:Fact (Nat.Prime p):= ⟨KoalaBear.is_prime⟩
local instance field_char:CharP FX p:=
  charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial K) FX) p

private theorem coordinate_support {ι:Type*} (B:Module.Basis ι FX (FrobSpace FX p 1))
    (j:ι) (u:Fin 3 → Fin (p ^ 1)) {Q:Jets} {m:Fin 3 →₀ ℕ}
    (hm:m ∈ (frobCoord p 1 B j u Q).support) :
    ∃ v ∈ Q.support,∀ i,p * m i ≤ v i:=by
  refine ⟨(p ^ 1) • m + remToFinsupp u,?_,?_⟩
  · rw [MvPolynomial.mem_support_iff,coeff_frobCoord] at hm
    by_contra hbad
    have hc:=MvPolynomial.notMem_support_iff.mp hbad
    apply hm
    rw [hc,show (⟨0⟩:FrobSpace FX p 1) = 0 from rfl,map_zero,Finsupp.zero_apply]
  · intro i
    simp only [Finsupp.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,
      remToFinsupp_apply,pow_one]
    exact Nat.le_add_right _ _

private theorem zeroIdeal {R:Type*} [CommRing R] {q:ℕ} (hq:0 < q) :
    frobeniusIdeal (⊥ :Ideal R) q ≤ ⊥ :=by
  rw [frobeniusIdeal,Ideal.span_le]
  rintro y ⟨f,hf,hy⟩
  apply Ideal.mem_bot.mpr
  exact hy.trans ((congrArg (fun a:R => a ^ q) (Ideal.mem_bot.mp hf)).trans
    (zero_pow hq.ne'))

/-- A single basis coordinate, chosen using only nonvanishing of Q. -/
theorem block_extraction:Part07.BlockExtraction:=by
  classical
  intro Q hn
  let B:=Module.Basis.ofVectorSpace FX (FrobSpace FX p 1)
  have ex: ∃ j,∃ u:Fin 3 → Fin (p ^ 1),frobCoord p 1 B j u Q ≠ 0:=by
    by_contra! hall
    have hz:Q ∈ frobeniusIdeal (⊥ :Ideal Jets) (p ^ 1):=
      mem_frobeniusIdeal_of_forall_frobCoord_mem p 1 B _
        (fun j u => Ideal.mem_bot.mpr (hall j u))
    have hb:=zeroIdeal (R:=Jets) (pow_pos (Fact.out:p.Prime).pos 1)
    exact hn (Ideal.mem_bot.mp (hb hz))
  obtain ⟨j,u,hne⟩:=ex
  refine ⟨_,hne,fun _ hm => coordinate_support B j u hm,?_⟩
  intro x hx
  exact RingHom.mem_ker.mp (frobCoord_mem_of_mem_frobeniusIdeal p 1 B j u
    (RingHom.ker (MvPolynomial.eval x)) (mem_point_power hx))

/-- The strict loss test selects grade 127. The next grade is beyond
what this mass certifies. The last three quotients are the degree,
index and last-variable caps after taking a single block. -/
theorem grade127_arithmetic :
    A = 179633 ∧ Part07.lastCut = 826311799 ∧ Part07.step = 48564 ∧
    Part07.orderAt 0 = 17015 ∧
    3 * 126 * 5068876050 < 4 * Part07.mass ∧
    4 * Part07.mass ≤ 3 * 127 * 5068876050 ∧
    Part07.boost = 50331649 ∧
    (Part07.boost - 1) * 127 ≤ 3 * (p - 1) ∧
    3 * (p - 1) < Part07.boost * 127 ∧
    Part07.boost * 6251 / p = Part07.pointCaps.B ∧
    Part07.boost * 1959 / p = Part07.pointCaps.J ∧
    Part07.boost * 979 / p = Part07.pointCaps.C:=by decide

/-- The two numerical outputs of the weight filtration at the new agreement.
The first bound is on the native kernel, the second on the sum of orders. -/
theorem donor_rank_mass (w:Node → K) :
    23356545898533340 ≤ Module.finrank K (P5_8_3.rows w 826311799) ∧
    480943618700 ≤ ∑ i ∈ Finset.range 17015,Module.finrank FX (Part07.U w (i + 1)):=
  ⟨Part07.donor_dimension w,Part07.simultaneous_mass w⟩

theorem factor_supply (w:Node → K) :
    ∃ Q S C,Q ≠ 0 ∧ P5_8_3.dM (P5_8.caps Q) Part07.pointCaps ∧
      Part07.FactorCover w Q S C ∧ Part07.total S ≤ 147 ∧ Part07.index S ≤ 46 ∧
      ∀ f ∈ close A w,∃ G ∈ S,PolynomialDifferential.differentialSpecialization G f = 0:=
  Part07.cover_of_blocks block_extraction w


end
end Koala6980.Join01
