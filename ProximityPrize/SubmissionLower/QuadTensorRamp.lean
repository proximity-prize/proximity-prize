import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorPlait
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem dune_fee51 (u:ℕ) (hu:u≤6) :
    toll 1292 301 14314 (1427-u) + toll 842 301 14314 (527-u) ≤
      (toll 842 301 14314 (977-u) + toll 1292 301 14314 (977-u)) + toll 1292 301 14314 (527-u) + 549433104107*Tensor.sand 5 (u) + 6994894337294336 := by
  interval_cases u <;> decide +kernel

private theorem Data.dune51 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 1297 302 14315)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.sand 5 (μ i))+51543180 ≤ 19824300+78*altitude 132162 F) : False := by
  have w : Room 5 1 847 302 14315 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=450) w hc hit 527 450 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => dune_fee51 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*42855782120375 + 2779632352170052106700 +
    (450*I.card+93966735)*427360536121 + I.card*50399875386849312 +
    (∑ i∈I, (toll 842 301 14314 (977-μ i) + toll 1292 301 14314 (977-μ i))) + 0 + I.card*5585043861353088 + (∑ i∈I, toll 1292 301 14314 (527-μ i)) ≤
    2823077861430660108576 + I.card*21016086252720912 + 450*I.card*523478024221 +
    I.card*22397794690596048 + (∑ i∈I, toll 1292 301 14314 (1427-μ i)) + I.card*5585043861353088 + (∑ i∈I, toll 842 301 14314 (527-μ i)) at ht
  omega

private theorem dune_fee61 (u:ℕ) (hu:u≤7) :
    toll 1687 286 11842 (2467-u) + toll 692 286 11842 (477-u) ≤
      (toll 692 286 11842 (1472-u) + toll 1687 286 11842 (1472-u)) + toll 1687 286 11842 (477-u) + 245994578273*Tensor.sand 6 (u) + 36938568236750771 := by
  interval_cases u <;> decide +kernel

private theorem Data.dune61 (h : Data Γ g S T I site value F 6 1 132162 μ)
    (hc : Cuts Γ g S T F 1693 287 11843)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤7)
    (hh : 792972≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.sand 6 (μ i))+71367480 ≤ 28546992+90*altitude 132162 F) : False := by
  have w : Room 6 1 698 287 11843 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=995) w hc hit 477 995 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => dune_fee61 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*22139512044650 + 1203347661006928394958 +
    (995*I.card+85051485)*303097229974 + I.card*97155402241072896 +
    (∑ i∈I, (toll 692 286 11842 (1472-μ i) + toll 1687 286 11842 (1472-μ i))) + 0 + I.card*2942648123322096 + (∑ i∈I, toll 1687 286 11842 (477-μ i)) ≤
    1229516908743208587264 + I.card*23732416262854656 + 995*I.card*449440342449 +
    I.card*36373393671972336 + (∑ i∈I, toll 1687 286 11842 (2467-μ i)) + I.card*2946084570713088 + (∑ i∈I, toll 692 286 11842 (477-μ i)) at ht
  omega

private theorem dune_fee71 (u:ℕ) (hu:u≤8) :
    toll 644 237 10236 (999-u) + toll 240 237 10236 (191-u) ≤
      (toll 240 237 10236 (595-u) + toll 644 237 10236 (595-u)) + toll 644 237 10236 (191-u) + 29954238305*Tensor.sand 7 (u) + 3714489870316447 := by
  interval_cases u <;> decide +kernel

private theorem Data.dune71 (h : Data Γ g S T I site value F 7 1 132162 μ)
    (hc : Cuts Γ g S T F 651 238 10237)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤8)
    (hh : 925134≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.sand 7 (μ i))+94363668 ≤ 37798332+102*altitude 132162 F) : False := by
  have w : Room 7 1 247 238 10237 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=404) w hc hit 191 404 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => dune_fee71 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*3055332307195 + 64601219907428102472 +
    (404*I.card+34056255)*176269643969 + I.card*8257920390586072 +
    (∑ i∈I, (toll 240 237 10236 (595-μ i) + toll 644 237 10236 (595-μ i))) + 0 + I.card*208689728570712 + (∑ i∈I, toll 644 237 10236 (191-μ i)) ≤
    70278644017513938984 + I.card*1391041807319648 + 404*I.card*220584280345 +
    I.card*3088978782206352 + (∑ i∈I, toll 644 237 10236 (999-μ i)) + I.card*261779987656576 + (∑ i∈I, toll 240 237 10236 (191-μ i)) at ht
  omega

theorem Data.no_sand {d : ℕ} (h : Data Γ g S T I site value F d 1 132162 μ)
    (hd : 5≤d) (hd' : d≤7)
    (hc : ∀D b L : ℕ,D+b*d+2*d*(L+b)≤148980 → Cuts Γ g S T F D b L)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤d+1)
    (hh : d*132162≤altitude 132162 F)
    (hf : Tensor.sandBill I μ d (altitude 132162 F) 132162) : False := by
  interval_cases d
  · exact h.dune51 (hc _ _ _ (by decide)) hit hsize hμ hh hf
  · exact h.dune61 (hc _ _ _ (by decide)) hit hsize hμ hh hf
  · exact h.dune71 (hc _ _ _ (by decide)) hit hsize hμ hh hf

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {E R Q A : K[X][X]} {d N H x y z m t p w u q : ℕ}
    {U F G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
def scar (u : ℕ) := [0,0,1,3,7,13,19,26,33].getD u 0

def scarDisc (u w p t : ℕ) := floorDisc 5 w (if t=0 then u-p else 0)

private theorem scar_table :
    ∀u : Fin 9, ∀w : Fin 6, ∀p : Fin 2, ∀b : Bool,
    (b=true → u.val≤w.val+p.val+1 ∧ u.val-p.val≤5 ∧ (w.val=0 → u.val≤p.val)) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    scar u ≤ scarDisc u w p t+3*(p.val*(u.val-w.val))+7*t := by
  decide +kernel

theorem scar_local (hu : u≤8) (hw : w≤5) (hp : p≤1) (ht : u-1≤t+(w+p))
    (hv : t=0 → u-p≤5 ∧ (w=0 → u≤p)) :
    scar u ≤ scarDisc u w p t+3*(p*(u-w))+7*t := by
  have h := scar_table ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => ⟨by omega,hv hz⟩)
  have h₁ := h false (by simp)
  simp only [scarDisc,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem scar_order (hu : u≤8)
    (hQ : Q.natDegree=5) (hR : R.natDegree=1) (hE : E.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((5:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hv : vertical_order (moved a b (C U*(Q*R))) u)
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(scar u-7*U.rootMultiplicity a) ∣
      polarDisc 5 Q*(resultant R E 1 2)^3 := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  rw [map_mul,moved_cast,map_mul] at hB hv
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have hh (hz : U.rootMultiplicity a=0) : vertical_order (moved a b Q) (u-p) := by
    apply vertical_linear (by rw [moved_natDegree,hR]) (moved_full a b hr) hp
    rw [mul_comm]
    exact vertical_scalar hU hv hz
  have hloc (hz : U.rootMultiplicity a=0) : u-p≤5 ∧ (w=0 → u≤p) := by
    refine ⟨vertical_cap (by rw [moved_natDegree,hQ]) (prim_moved hq a b) (hh hz),?_⟩
    intro hw₀
    by_contra! hn
    apply hw.high
    intro j
    by_cases hj : j=0
    · rw [hj,hw₀,Nat.sub_zero,pow_one]
      exact hh hz 0 (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have h₁ : («X»-C a)^(scarDisc u w p (U.rootMultiplicity a)) ∣ polarDisc 5 Q := by
    rw [←xd_taylor,scarDisc,←polarDisc_moved a b (e:=4) hQ he]
    refine floor_disc hw.low ?_
    split
    · exact hh ‹_›
    exact fun j hj => (by omega)
  have h₂ : («X»-C a)^(p*(u-w)) ∣ resultant R E 1 2 := by
    have hx := moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    exact order_resultant hp' hp.low (exact_cut hw hD)
  have hfee := scar_local hu hw' hp' (by omega : u-1≤U.rootMultiplicity a+(w+p)) hloc
  have h₃ := mul_dvd_mul h₁ (pow_dvd_pow_of_dvd h₂ 3)
  rw [←pow_mul,←pow_add,mul_comm (p*(u-w))] at h₃
  exact (pow_dvd_pow _ (by omega)).trans h₃

end Aster71.Plane.Cramer.Tensor
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {E R Q A : K[X][X]} {d N H x y z m : ℕ} {U F G : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
def scarBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,scar (μ i))+10*(7*N) ≤ 26*N+10*H

theorem scar_total (hQ : Q.natDegree=5) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((5:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 7*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤7)
    (hrel : IsRelPrime R E) (hdisc : polarDisc 5 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤8)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    scarBill I μ H N := by
  have hq₀ := left_ne_zero_of_mul hn
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,hQ] at hl
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N (2*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hE : E.natDegree≤2 := by omega
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hrel
  rw [hR] at hv
  let s (i : ι) := 7*(F*G).rootMultiplicity (site i)
  let f (i : ι) := scar (μ i) - s i
  have hh : (∑i∈I,f i) ≤ (polarDisc 5 Q*(resultant R E 1 2)^3).natDegree :=
    charge_length (mul_ne_zero hdisc (pow_ne_zero _ hv)) hi (fun i h =>
      scar_order (hμ i h) hQ hR hE hq hr he hU
        (hc i h).2.1 (vertical_contact (hc i h).2.2) (hm i h))
  rw [natDegree_mul hdisc (pow_ne_zero _ hv),natDegree_pow] at hh
  have h₅ := degree_resultant (crest_weighted_iff.mp hy.le) hw
  have h₆ := polarDisc_height (e:=4) (crest_weighted_iff.mp hx.le)
  rw [show 4+1=5 by decide] at h₆
  have hs : (∑ i∈I,s i) ≤ 7*F.natDegree := by
    rw [show (∑ i∈I,s i) = 7*∑i∈I,(F*G).rootMultiplicity (site i) by rw [mul_sum]]
    exact Nat.mul_le_mul_left _ hS
  have ht : (∑i∈I,scar (μ i)) ≤ (∑i∈I,f i)+(∑i∈I,s i) := by
    rw [←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold f;omega
  unfold scarBill
  omega

end Aster71.Plane.Cramer.Tensor
end
