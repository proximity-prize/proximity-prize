import ProximityPrize.SubmissionLower.Slice95
import ProximityPrize.SubmissionLower.Solve12Profile
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option Elab.async false
set_option maxRecDepth 32000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] {D E:Surfaces F ι} {J:Columns}


def shrink96 (x r:Shape) (k:ℕ) :ℕ:=
   min (shrink95 x r k) (Proof08.dim95 x.b x.j k)

def test96 (x r:Shape) (u:ℕ) : Bool:=
  decide (850 ≤ u ∧ 13920 < (u+1)*x.j ∧ sum86 (shrink96 x r) 0 1 u + 14*supportSize < sourceMass)

theorem bad96 {x r:Shape} {u:ℕ} (test:test96 x r u=true) (t:ℕ) :
    prefixMass (shrink96 x r) t + 14*supportSize < sourceMass:=by
  unfold test96 at test
  obtain ⟨htail,hl,hu⟩:=of_decide_eq_true test
  rw [←sum90] at hu
  apply lt_of_le_of_lt (Nat.add_le_add_right _ _) hu
  unfold prefixMass
  by_cases ht:t≤u
  · exact sum_le_sum_of_subset (range_mono ht)
  · apply le_of_eq
    symm
    refine sum_subset (range_mono (by omega:u≤t)) ?_
    intro i _ h
    have := Nat.mul_le_mul_right x.j (show u+1 ≤ i+1 by simp at h;omega)
    have hlt : bank.j < (i+1)*x.j := hl.trans_le this
    simp [shrink96,shrink95,show 850 ≤ i+1 by simp at h;omega,shrink90,narrow89,hlt]
end
end Koala6979.Part41.Slices88

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}


variable {T:Finset Surface}
open Part41.Slices88

theorem delayedChart96 (wt:Surface → ℕ) (hb: ∀ P ∈ T,Branch w P) (f:Jets) (hn:f≠0) (early:Early w f)
    (avoid:∀ P ∈ T,f∉P)
    (hpos:1≤(shape4 f).t)
    (has:3*(shape4 f).t≤(shape4 f).j)
    {a:ℕ} (hxb:a≤(shape4 f).b)
    {r:Shape} {z:ℕ}
    (test:test96 ⟨a,(shape4 f).j,1⟩ r z=true) :
    Part41.Chart85 (data wt hb) r:=by
  by_contra no
  let D:=data wt hb
  let A:=Part21.U w
  let V:=fun k=>A (14+k)
  have sub (k:ℕ):V k ≤ Part41.layer D jetColumns24000 (k+11):=by
    intro W hW
    refine (Part41.mem_layer D).mpr ⟨Part21.support_spanAt (t:=Part21.limit (14+k)) hW,?_⟩
    intro P hP
    letI:P.IsPrime:= (hb P hP).prime
    rw [show k+11=14+k-3 by omega]
    exact (sym_iff (P:=P) (f:=W) (r:=14+k-3)).mpr
      ((hb P hP).retains.span (hb P hP).prime (14+k) hW)
  have pow (k:ℕ) (W:Jets) (h:W∈V k):f^k ∣ W:=by
    have hz:=early.span (14+k) h
    rw [show 14+k-14=k by omega] at hz
    exact hz
  have m (i:ℕ):dim w i ≤ Part41.supportSize:=by
    have h₀ : A i ≤ Part41.layer D jetColumns24000 0:=by
      intro W hW
      refine (Part41.mem_layer D).mpr ⟨Part21.support_spanAt (t:=Part21.limit i) hW,?_⟩
      intro P hP
      letI:=D.prime P hP
      simp [MemSymbolicPower,Ideal.one_eq_top]
    have _:=Part41.layer_finite D jetColumns24000 0
    exact (Submodule.finrank_mono h₀).trans (le_of_eq
      ((Part41.ranks_zero D jetColumns24000).trans columns_card))
  have start : (∑ i∈range 14, dim w (i+1)) ≤ 14*Part41.supportSize:=
    (sum_le_sum (s:=range 14) fun i _=>m (i+1)).trans (by simp)
  have h:=source_mass w
  have mono:Monotone (Part41.prefixMass (dim w)):=fun i j hij=>sum_le_sum_of_subset (range_mono hij)
  have big:=h.trans (mono (Nat.le_add_left Part21.layers 14))
  have rest : (∑ i∈range Part21.layers, dim w (14+i+1)) ≤
      Part41.prefixMass (shrink96 ⟨a,(shape4 f).j,1⟩ r) Part21.layers:=by
    refine Finset.sum_le_sum ?_
    intro i _
    rw [show 14+i+1=14+(i+1) by omega]
    refine le_min ?_ (Proof08.exact95 (Solve12.source w) hn (k:=14+(i+1)) (pow (i+1))
      (Solve12.fits95 w _) hxb le_rfl hpos)
    exact shrinkRank95 (D:=D) (x:=⟨a,(shape4 f).j,1⟩) (fun P hP=>letI:P.IsPrime:=(hb P hP).prime; (hb P hP).smooth) columns_box (fun P hP=>(hb P hP).height)
      V sub hn avoid pow hxb rfl hpos has no (i+1) (by omega)
  unfold Part41.prefixMass at big
  rw [sum_range_add] at big
  have contra:=bad96 test Part21.layers
  exact (not_lt_of_ge ((big.trans (Nat.add_le_add start rest)).trans_eq (Nat.add_comm _ _))) contra
end
end Koala6979.Join03

namespace Koala6979.Solve12
open Part41.Slices88
theorem fit96_32 : test96 ⟨32,9,1⟩ ⟨29,13,1⟩ 1546=true:=by decide +kernel
theorem fit96_28 : test96 ⟨28,10,1⟩ ⟨29,13,1⟩ 1392=true:=by decide +kernel
theorem fit96_22 : test96 ⟨22,11,1⟩ ⟨29,13,1⟩ 1265=true:=by decide +kernel
theorem fit96_17 : test96 ⟨17,12,1⟩ ⟨29,13,1⟩ 1160=true:=by decide +kernel
theorem fit96_11 : test96 ⟨11,13,1⟩ ⟨29,13,1⟩ 1070=true:=by decide +kernel

end Koala6979.Solve12
