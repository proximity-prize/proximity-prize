import ProximityPrize.SubmissionLower.PanelBase
import ProximityPrize.SubmissionLower.TiltRank
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Banner
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d l n u w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {H : Form k} {P : Labels k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}
variable {cap : ℕ → ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

private theorem panel_sub {x y z r : ℕ} (h : x≤y) (he : y+z ≤ r) : x≤r-z := by omega

private theorem panel_sum {n₀ S m depth x : ℕ} {paid delta : ℕ → ℕ}
    (hd : x≤depth)
    (hb : (l+1)*m+(l+1)*(n₀*S) ≤ ∑ r∈range x,delta r)
    (hh : ∑ r∈range depth,paid r ≤ (l+1)*(c+m))
    (h : ∀ r,delta r ≤ paid r) :
    (∑ r ∈ range depth,(paid r-delta r)) ≤ (l+1)*(c-n₀*S) := by
  have he : (∑ r ∈ range depth,(paid r-delta r))+(∑ r ∈ range depth,delta r) =
      ∑ r ∈ range depth,paid r := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun r _ => Nat.sub_add_cancel (h r)
  have hb' : (l+1)*m+(l+1)*(n₀*S) ≤ ∑ r∈range depth,delta r :=
    hb.trans (sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun _ _ _ => Nat.zero_le _))
  rw [Nat.mul_add] at hh
  rw [Nat.mul_sub]
  omega

private theorem budget_sup {R : Type} [CommRing R] [Algebra E R] {U W : Submodule E R}
    [Module.Finite E U] [Module.Finite E W] {j S : ℕ} (hj : j≤l) (hu : U≤W)
    (hs : 0<S → finrank E (Banner.palette l U)+(l+1)*S ≤ finrank E (Banner.palette l W)) :
    finrank E ↥(Banner.palette l U ⊔ Banner.palette j W) + (l-j)*S ≤ finrank E (Banner.palette l W) := by
  by_cases hn : 0<S
  · have h := hs hn
    rw [palette_dim,palette_dim,←Nat.mul_add] at h
    have h₀ := Nat.le_of_mul_le_mul_left h (by omega : 0<l+1)
    have hb := Nat.mul_le_mul_left (l-j) h₀
    rw [Nat.mul_add] at hb
    have hsub : Banner.palette j U ≤ Banner.palette l U ⊓ Banner.palette j W :=
      le_inf (palette_mono hj le_rfl) (palette_mono le_rfl hu)
    have hf : Module.Finite E ↥(Banner.palette l U ⊓ Banner.palette j W) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have he := Submodule.finrank_mono hsub
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (Banner.palette l U) (Banner.palette j W)
    rw [palette_dim] at he
    rw [palette_dim,palette_dim] at hm
    rw [palette_dim]
    have hl : l+1=(l-j)+(j+1) := by omega
    rw [hl,Nat.add_mul (l-j)] at hm ⊢
    omega
  rw [Nat.eq_zero_of_not_pos hn,Nat.mul_zero,Nat.add_zero]
  exact Submodule.finrank_mono (sup_le (palette_mono le_rfl hu) (palette_mono hj le_rfl))

theorem tilt_union {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}
    {S : ℕ}
    (hs : 0<S → finrank E (tiltRoof φ l a w z q₀ L₀)+(l+1)*S ≤
      finrank E (DoubleCut.roofC φ l a w z q₀ r₀ (w+1)))
    (j : ℕ) (hj : j≤l) :
    finrank E ↥(tiltRoof φ l a w z q₀ L₀ ⊔ DoubleCut.roofC φ j a w z q₀ r₀ (w+1)) +
      (l-j)*S ≤ finrank E (DoubleCut.roofC φ l a w z q₀ r₀ (w+1)) := by
  unfold tiltRoof DoubleCut.roofC at hs ⊢
  refine budget_sup hj ?_ hs
  apply Submodule.map_mono
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  rw [strip_all]
  exact (mem_filter.mp (mem_tilt.mp hF x hx)).1

theorem sievePanels {n₀ S x m : ℕ} {trim : Submodule E M} [Module.Finite E trim]
    {eligible : ℕ → ℕ → ℕ → Prop} [Module.Finite k V] (hz : faithful H E ρ)
    (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀)
    (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀)
    (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : ∀ j,cap j 0=⊥) (hc : ∀ j,Monotone (cap j))
    (hf : ∀ t,Module.Finite E (cap l t))
    (hm : ∀ j t,finrank E (cap j (t+1))=finrank E (cap j t)+(j+1)*fees t)
    (hcap : ∀ j≤l,∀ t≤w,cap j (t+1)≤cap l (w+1))
    (hV : ∀ P ∈ V,ρ P ∈ cap l (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c+m)
    (he : ∀ t≤w,eligible l t (bdr t)) (hmin : n₀≤x) (hx : ∀ t≤w,x≤bdr t)
    (gift : Swell.Panel.Gift fees eligible w l x n₀ m)
    (htrim : ∀ P ∈ V,ρ P ∈ trim)
    (hsize : 0<S → finrank E trim+(l+1)*S ≤ finrank E (cap l (w+1)))
    (hunion : ∀ j≤l,finrank E ↥(trim ⊔ cap j (w+1))+(l-j)*S ≤ finrank E (cap l (w+1)))
    (hp : (l+1)*(c-n₀*S)+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ j≤l,∃ r,eligible j t r ∧
      ∃ y ∈ fleet E ρ (Banner.layer V H l a w d n r),y ∈ cap j (t+1) ∧ y≠0 := by
  by_contra! hbad
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap l (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hbad t ht l le_rfl _ (he t ht))
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),Polynomial.C H ∣ P :=
    fun P hP => zero_factor hz (hbad w le_rfl l le_rfl _ (he w le_rfl) _ (enters hP) (hV P hP.1))
  let paid := due w (fun t => (l+1)*fees t) bdr
  have hh : (∑ r ∈ range (bdr w),paid r) ≤ (l+1)*(c+m) := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hdim (j i : ℕ) : finrank E (cap j i) = (j+1)*(∑ t∈range i,fees t) := by
    induction i with
    | zero => rw [h₀,finrank_bot,sum_range_zero,mul_zero]
    | succ i ih => rw [hm,ih,sum_range_succ,Nat.mul_add]
  have full (r : ℕ) (hr : r<x) : paid r = finrank E (cap l (w+1)) := by
    unfold paid due
    rw [hdim,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    exact ite_eq_left (hr.trans_le (hx t (Nat.le_of_lt_succ (mem_range.mp ht))))
  obtain ⟨delta,hd,hδ⟩ := gift S
  have charge (r : ℕ) : layerLimit E ρ (Banner.layer V H l a w d n r) (paid r-delta r) ∧ delta r≤paid r := by
    by_cases hv₁ : delta r ≠ 0
    · obtain ⟨h₂,h₁⟩ := hδ r hv₁
      rw [full r h₂]
      rcases h₁ with h₁|⟨j,hj,t,ht,ht',hr'⟩
      · have hsz := hsize (by by_contra h; rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero] at h₁; exact hv₁ h₁)
        rw [h₁]
        refine ⟨?_,(Nat.le_add_left ..).trans hsz⟩
        intro t p hp' hi
        have hx₁ : Submodule.span E (Set.range fun i => ρ (p i)) ≤ trim := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i,rfl⟩
          exact htrim _ (hp' i).1
        have ht := Submodule.finrank_mono hx₁
        rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
        exact panel_sub ht hsz
      have hsave : delta r = finrank E (cap j (t+1))+(l-j)*S := by rw [hdim,hr']
      rw [hsave]
      let U := fleet E ρ (Banner.layer V H l a w d n r)
      have hU : U ≤ cap l (w+1) := fleet_le hV H l a d n r
      have hT : U ≤ trim := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p,hp,rfl⟩
        exact htrim p hp.1
      have hW := hcap j hj t ht
      have hfin := hf (w+1)
      have hu : Module.Finite E U := Submodule.finiteDimensional_of_le hU
      have hw : Module.Finite E (cap j (t+1)) := Submodule.finiteDimensional_of_le hW
      have hw' : Module.Finite E (cap j (w+1)) :=
        Submodule.finiteDimensional_of_le (hcap j hj w le_rfl)
      have hdis : Disjoint U (cap j (t+1)) := Submodule.disjoint_def.mpr (hbad t ht j hj r ht')
      have hboth := Submodule.finrank_sup_add_finrank_inf_eq U (cap j (t+1))
      rw [hdis.eq_bot,finrank_bot,add_zero] at hboth
      have hsize' := hboth.ge.trans (Submodule.finrank_mono (sup_le_sup hT (hc j (Nat.succ_le_succ ht))))
      have hsum := (Nat.add_le_add_right hsize' ((l-j)*S)).trans (hunion j hj)
      rw [Nat.add_assoc] at hsum
      refine ⟨?_,(Nat.le_add_left ..).trans hsum⟩
      intro s p hp' hi
      have hx₁ : Submodule.span E (Set.range fun i => ρ (p i)) ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact enters (hp' i)
      have ht := Submodule.finrank_mono hx₁
      rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
      exact panel_sub ht hsum
    rw [not_ne_iff.mp hv₁,Nat.sub_zero]
    exact ⟨fleet_limit (h₀ l) (hc l) hf (fun t _ => hm l t) hV hr r,Nat.zero_le _⟩
  have htotal := panel_sum (S:=S) (hx w le_rfl) hd hh (fun r => (charge r).2)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=fun r => paid r-delta r) (m:=bdr w) hz (fun r _ => (charge r).1)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add htotal (layer_stopC htop hp₀ hsl hv hs)))

end Aster71.Bevel
end
