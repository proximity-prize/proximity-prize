import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.A6966FinalAnchorSpace
import ProximityPrize.SubmissionLower.Fast063

set_option Elab.async false

-- merged module A6966AnchorBlock
section Merged_A6966AnchorBlock
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace A6966AnchorBlock
open K1_13 K1_13_1_1 MvPolynomial
open SoundnessAnchor (Powers)
noncomputable section




end
end A6966AnchorBlock

end Merged_A6966AnchorBlock

-- merged module A6966Rows
section Merged_A6966Rows

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace A6966Rows
open AnchorPivot82180 (Data Sound E encode mon sound_monomial monoData sound_one)
open AnchorPivot82190 (allData allPoly all_ok)
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder orderCutoff bandCount bandSpace_finite finrank_bandSpace)
open MvPolynomial
open scoped BigOperators

abbrev Factor := Fin 9 × ℕ
def measure : List Factor → Data
  | [] => Data.unit
  | (i,k)::xs => ((allData i).times k).plus (measure xs)
noncomputable def product : List Factor → Form
  | [] => 1
  | (i,k)::xs => allPoly i^k * product xs
theorem product_ok (xs : List Factor) : Sound (measure xs) (product xs) := by
  induction xs with
  | nil => exact sound_one
  | cons t ts ih => exact ((all_ok t.1).pow t.2).mul ih

structure Row where
  tag : ℕ
  index : ℕ
  ord : ℕ
  e : E
  factors : List Factor
  deriving DecidableEq
def Row.bounds (r : Row) := (monoData r.e).plus (measure r.factors)
noncomputable def Row.form (r : Row) := mon r.e * product r.factors
theorem Row.sound (r : Row) : Sound r.bounds r.form :=
  (sound_monomial r.e).mul (product_ok r.factors)


theorem band_mono {d a b : ℕ} {l h l' h' : ℤ} (hl : l' ≤ l) (hh : h ≤ h') (ht : a ≤ b) :
    bandSpace d l h a ≤ bandSpace d l' h' b := by
  intro p hp
  apply (MvPolynomial.mem_restrictSupport_iff Geom).mpr
  intro e he
  obtain ⟨hd,hlo,hhi,hf⟩ := (MvPolynomial.mem_restrictSupport_iff Geom).mp hp he
  exact ⟨hd,hl.trans hlo,hhi.trans hh,hf.trans ht⟩


open AnchorPivot82180 (independent)


end A6966Rows

end Merged_A6966Rows

-- merged module A6966FinalRankCore
section Merged_A6966FinalRankCore

namespace A6966FinalRankCore
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace bandCount backShift targetOrder bandSpace_finite finrank_bandSpace)
open AnchorPivot82180 (encode)
open MvPolynomial
open scoped BigOperators
open A6966Rows (band_mono)
open AnchorPivot82180 (independent)

abbrev Row := A6966Rows.Row

def orderCutoff (s : ℕ) (g : ℤ) : ℤ := 106 - (s : ℤ) - g

private def accept (s : ℕ) (g : ℤ) (r : Row) : Bool :=
  decide (-g ≤ (r.index : ℤ) ∧ (orderCutoff s g).toNat ≤ r.ord)

noncomputable def blockAt (d s : ℕ) (g : ℤ) : bandSpace d (-g) 58 15 →ₗ[Geom] Form :=
  ((weightedTruncation targetOrder (orderCutoff s g).toNat).comp
    backShift.toLinearMap).domRestrict _

def good (d : ℕ) (r : Row) : Bool :=
  let x := r.bounds
  decide (x.deg = d ∧ r.index ≤ x.lo ∧ x.hi ≤ 58 ∧ x.top ≤ 15 ∧ r.ord ≤ x.ord ∧ x.tag = r.tag)

def gradeFee (s : ℕ) (rows : List Row) : ℕ :=
  (rows.map (fun r => 106 + r.index - (s + r.ord))).sum

def covers (d : ℕ) (rows : List Row) : Prop :=
  ∀ i : Fin 59, bandCount d (i.val : ℤ) 58 15 ≤
    (rows.filter (fun r => decide (i.val ≤ r.index))).length

private theorem row_kernel (d s : ℕ) (g : ℤ) (r : Row) (hv : good d r = true)
    (ha : accept s g r = true) :
    ∃ w : LinearMap.ker (blockAt d s g), ((w.val : Form) = r.form) ∧
      (encode (w.val : Form)).degree = (r.tag : ℕ) := by
  obtain ⟨hd,hl,hh,ht,ho,hk⟩ := of_decide_eq_true hv
  obtain ⟨hl',ho'⟩ := of_decide_eq_true ha
  have hb := r.sound.band
  rw [hd] at hb
  let w : bandSpace d (-g) 58 15 := ⟨r.form,
    band_mono (hl'.trans (Int.ofNat_le.mpr hl)) (by exact_mod_cast hh) ht hb⟩
  have hw : w ∈ LinearMap.ker (blockAt d s g) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ (ho'.trans ho) r.sound.contact
  exact ⟨⟨w,hw⟩,rfl,r.sound.degree.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hk)⟩



theorem count_bound (rows : List Row) (d s : ℕ) (g : ℤ)
    (good : ∀ r ∈ rows, good d r = true)
    (sorted : rows.Pairwise fun a b => a.tag < b.tag) :
    Module.finrank Geom (LinearMap.range (blockAt d s g)) + (rows.filter (accept s g)).length ≤
      bandCount d (-g) 58 15 := by
  classical
  let use := rows.filter (accept s g)
  have memb (i : Fin use.length) : use.get i ∈ rows ∧ accept s g (use.get i) = true :=
    List.mem_filter.mp (List.get_mem use i)
  have hsort : use.Pairwise (fun a b => a.tag < b.tag) := sorted.sublist (List.filter_sublist ..)
  have hmono : StrictMono (fun i : Fin use.length => (use.get i).tag) :=
    fun _ _ h => hsort.rel_get_of_lt h
  have h (i : Fin use.length) := row_kernel d s g (use.get i) (good _ (memb i).1) (memb i).2
  let w (i : Fin use.length) := Classical.choose (h i)
  let embed : LinearMap.ker (blockAt d s g) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((bandSpace d (-g) 58 15).subtype.comp (LinearMap.ker (blockAt d s g)).subtype)
  have hw := independent embed w _ hmono.injective (fun i => (Classical.choose_spec (h i)).2)
  let : Module.Finite Geom (bandSpace d (-g) 58 15) := bandSpace_finite _ _ _ _
  have hc := hw.fintype_card_le_finrank
  have hd := (blockAt d s g).finrank_range_add_finrank_ker
  rw [finrank_bandSpace] at hd
  simpa only [Fintype.card_fin] using
    ((Nat.add_le_add_left hc (Module.finrank Geom (LinearMap.range (blockAt d s g)))).trans_eq hd)


private def charge (s : ℕ) (g : ℤ) (r : Row) : ℕ :=
  if -g ≤ (r.index : ℤ) ∧ r.ord < (orderCutoff s g).toNat then 1 else 0

private theorem filter_split (s : ℕ) (g : ℤ) (rows : List Row) :
    (rows.filter (fun r => decide (-g ≤ (r.index : ℤ)))).length =
      (rows.filter (accept s g)).length + (rows.map (charge s g)).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    by_cases hi : -g ≤ (r.index : ℤ) <;> by_cases ho : (orderCutoff s g).toNat ≤ r.ord <;>
      simp [hi,ho,accept,charge,lt_iff_not_ge,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem coverage_at {d : ℕ} {rows : List Row} (hc : covers d rows)
    (g : ℤ) (hg : -58 ≤ g) :
    bandCount d (-g) 58 15 ≤ (rows.filter (fun r => decide (-g ≤ (r.index : ℤ)))).length := by
  let i : Fin 59 := ⟨(-g).toNat,by omega⟩
  have hn (c f : ℕ) : max (0 : ℤ) (-g - 2*c - 3*f) =
      max 0 ((i.val : ℤ) - 2*c - 3*f) := by dsimp [i]; omega
  have hh : bandCount d (-g) 58 15 = bandCount d (i.val : ℤ) 58 15 := by
    simp only [bandCount,hn]
  have he (r : Row) : (-g ≤ (r.index : ℤ)) ↔ (i.val ≤ r.index) := by dsimp [i]; omega
  simp_rw [hh,he]
  exact hc i

private theorem charge_offsets (s : ℕ) (r : Row) :
    (∑ i : Fin 164, charge s ((i.val : ℤ) - 58) r) ≤ 106 + r.index - (s + r.ord) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => charge s ((i : ℤ) - 58) r)]
  unfold charge
  rw [Finset.sum_boole]
  have hs : (Finset.range 164).filter (fun i : ℕ => -((i : ℤ) - 58) ≤ r.index ∧
      r.ord < (orderCutoff s ((i : ℤ) - 58)).toNat) ⊆
      Finset.Ico (58 - r.index) (164 - (s + r.ord)) := by
    intro i hi
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp hi
    unfold orderCutoff at b
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have h := Finset.card_le_card hs
  rw [Nat.card_Ico] at h
  exact h.trans (by omega)

private theorem list_charge_offsets (s : ℕ) (rows : List Row) :
    (∑ i : Fin 164, (rows.map (charge s ((i.val : ℤ) - 58))).sum) ≤ gradeFee s rows := by
  induction rows with
  | nil => simp [gradeFee]
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    exact Nat.add_le_add (charge_offsets s r) ih

/-- Sum the individual rank charges once per pivot across all offsets of one grade. -/
theorem grade_bound (s d : ℕ) (rows : List Row) (hg : ∀ r ∈ rows, good d r = true)
    (hs : rows.Pairwise fun a b => a.tag < b.tag) (hc : covers d rows) :
    (∑ i : Fin 164, Module.finrank Geom (LinearMap.range (blockAt d s ((i.val : ℤ) - 58)))) ≤
      gradeFee s rows := by
  apply le_trans (Finset.sum_le_sum (g := fun i : Fin 164 =>
    (rows.map (charge s ((i.val : ℤ) - 58))).sum) ?_) (list_charge_offsets s rows)
  intro i _
  let g := (i.val : ℤ) - 58
  have h := count_bound rows d s g hg hs
  have u := coverage_at hc g (by dsimp [g]; omega)
  rw [filter_split s g rows] at u
  change Module.finrank Geom (LinearMap.range (blockAt d s g)) ≤ (rows.map (charge s g)).sum
  omega


end A6966FinalRankCore

end Merged_A6966FinalRankCore

-- merged module A6966FinalRankBlocks
section Merged_A6966FinalRankBlocks

/- Use the homogeneous-block decomposition in K1_13_1_1 with the
   homogenizing degree supplied by the anchor cap. -/
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace A6966FinalRankBlocks
noncomputable section
open K1_13 K1_13_1_1 MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open A6966FinalAnchorSpace
open scoped BigOperators
open K1_13_1_1 (liftJets liftJets_X lift_value liftImage liftPower liftVar lift_order lift_value_order project_monomial jet_index_formula value_hom source_monomial_expr form_monomial_expr merge merge_single)

private abbrev Local := LocalPolynomial Geom 3
private abbrev T : Local := MvPolynomial.X (localT 3)
private def offset (i : Fin 164) : ℤ := (i : ℕ) - (58 : ℤ)

private abbrev selectedBlock (s : ℕ) (g : ℤ) :=
  A6966FinalRankCore.blockAt (cap s) s g

private def postprocess (s : ℕ) (g : ℤ) : Form →ₗ[Geom] Local :=
  (projectLowContact 164).comp
    ((LinearMap.mulLeft Geom (T ^ (g + 58).toNat *
      (liftJets valueForm) ^ (s - cap s))).comp liftJets.toLinearMap)








































private def trimmed (u : JetVariable 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  u.some - Finsupp.single 0 (u.some.degree - cap u.some.degree)





































































































































private abbrev Block := Fin 143 × Fin 164
private abbrev Image (b : Block) := LinearMap.range (selectedBlock b.1 (offset b.2))
private def assemble : (∀ b : Block, Image b) →ₗ[Geom] Local :=
  merge (fun b => postprocess b.1 (offset b.2))





























































end
end A6966FinalRankBlocks

end Merged_A6966FinalRankBlocks
