import ProximityPrize.SubmissionLower.Edge7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators
noncomputable section

lemma reverse_fee {c : Tariff} (h : goodPrice c) {x : Box} (hd : x.d ≤ 21)
    (hr : 1 ≤ x.r) (hr' : x.r ≤ 4) (ha : x.a ≤ 490) (hb : x.b = 0) :
    flatFee (rev x) ⟨21,x.r,490,0⟩ 42 (2*x.r-1) ≤ bill c x := by
  apply le_trans _ (bill_min h x)
  simp only [flatFee,mix,zht,rev,hb,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,zero_mul]
  interval_cases h' : x.r <;> simp only [h',Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat] <;> omega

def back (f : Poly4) : Poly4 := MvPolynomial.map σB.symm.toRingHom f

lemma shifted_back (f : Poly4) : shifted (back f) = f := by
  unfold shifted back
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,map_X]

lemma back_bound (f : Poly4) : box (back f) ≤ box f :=
  box_le fun m hm => box_mem (support_map_subset σB.symm.toRingHom f hm)

lemma back_vanish {h k : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt k M Γ) {γ : K} (hγ : γ ∈ Γ) {g : Poly4} (ha : (box g).a = 0)
    (hv : eval (labelJet M F γ) g = 0) : eval (labelJet M F γ) (reflectSeed (back g)) = 0 := by
  have ht : (box (back g)).a = 0 := Nat.eq_zero_of_le_zero ((back_bound g).2.2.1.trans ha.le)
  obtain ⟨h0,h1,_,hz⟩ := σB_jetPoint_fixed M F hγ
  have he := transport_aux p7000 _ hz h0 h1 ht
  rw [shifted_back] at he
  rw [reflect_eval]
  apply σB.injective
  rw [map_zero]
  exact he.symm.trans hv

theorem reverse_boundary {u del} (M : P1.ModelAt 35193 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179011 M Γ) (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    {c : Tariff} (hc : goodPrice c) {f : Poly4} (hf : Irreducible f)
    (hsize : box f ≤ ⟨21,4,490,490⟩)
    (hr0 : 1 ≤ (box f).r) (ha0 : 1 ≤ (box f).a) (hb : (box f).b = 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (spin (jetPoint M F γ)) f = 0) :
    10 * (Δ.card : ℤ) ≤ bill c (box f) := by
  obtain ⟨hd,hr,ha,_⟩ := hsize
  change (box f).d ≤ 21 at hd
  change (box f).r ≤ 4 at hr
  change (box f).a ≤ 490 at ha
  let g := reflectSeed f
  have hi : Irreducible g := reflect_irr hf
  have hg : box g = rev (box f) := box_reflect f
  have huv (γ) (hγ : γ ∈ Δ) : eval (labelJet M F γ) g = 0 :=
    (reflect_eval M F γ f).trans (hv _ hγ)
  have h0 : (box g).a = 0 := by rw [hg];exact hb
  have hy : box (reflectSeed (back g)) ≤ ⟨21,(box f).r,490,0⟩ := by
    rw [box_reflect]
    have ht := (back_bound g).trans hg.le
    exact ⟨ht.1.trans hd,ht.2.1,ht.2.2.2.trans ha,ht.2.2.1.trans hb.le⟩
  have hnd : ¬ g ∣ reflectSeed (back g) := by
    intro hdv
    have hn : reflectSeed (back g) ≠ 0 := by
      intro he
      have hz := reflectSeed.injective (he.trans (map_zero _).symm)
      apply hi.ne_zero
      rw [← shifted_back g,hz]
      exact map_zero _
    have he := ((box_dvd hn hdv).trans hy).2.2.2
    rw [hg] at he
    exact Nat.not_lt_of_le he ha0
  refine le_trans ?_ (reverse_fee hc hd hr0 hr ha hb)
  refine pairEstimate M F hlo hhi hi hnd hg.le hy (Box.rd f) ?_ (by decide)
    ?_ (by decide) ?_ ?_ ?_ ?_ hs huv
    (fun γ hγ => back_vanish M F (hs hγ) h0 (huv γ hγ))
  all_goals (try simp only [rev,p7000]) <;> omega

end
end Koala7039.Projection
