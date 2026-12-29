import ProximityPrize.SubmissionLower.TiltRim7113
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
variable {k ι : Type} [Field k]
  {a w m z p R y d n c C N L l : ℕ}

def facetCollect (k : Type) [Field k] (a w z p R L d n : ℕ) :=
  seriesSpace k (tiles a w z p R L) (fun x => n-d*x.degree)

instance facetFinite : Module.Finite k (facetCollect k a w z p R L d n) := space_finite

theorem facetPhysical (hz : z ≤ l) :
    facetCollect k a w z p R L d n ≤ Contact.physical k a w l d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  obtain ⟨hd,hw,h₃,_⟩ := tile.mp ha
  exact ⟨Contact.entry.mpr ⟨hd,hw,h₃.trans hz⟩,hb⟩

theorem facetMapped (α β : k) (a w z p R L m d n : ℕ) :
    (facetCollect k a w z p R L d n).map (channel α β m) ≤ targets α a w z p R L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem facetEstimate [Fintype ι] (pin msg : ι → k) (hz : z ≤ l)
    (a w p R L m d n : ℕ) :
    volume a w z p R L d n ≤ Fintype.card ι * bill a w z p R L m +
      finrank k (vault pin msg m a w l d n) := by
  rw [show volume a w z p R L d n = finrank k (facetCollect k a w z p R L d n)
    from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=facetCollect k a w z p R L d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun _ hF he => mem_vault.mpr
      ⟨facetPhysical hz hF,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)

theorem facetVolume (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ n)
    (hs : rectangle (massAt a w z p R L d n) (w+1) 256 = N) :
    volume a w z p R L d n = N := by
  rw [mass ha hl hn]
  rwa [rectangle_eq] at hs

theorem facetNoTrim (h : m+w ≤ a+2*z+4) :
    Trim.errorFix a w z m = 0 := by
  have hv : Trim.arg w m a z = 0 := by unfold Trim.arg; omega
  simp [Trim.errorFix,hv,Trim.correction]

theorem facetNoSurplus (h : m+w+y ≤ a+4*z) :
    Bevel.surplus a w z y m = 0 := by
  refine sum_eq_zero ?_
  rintro ⟨i,j,b,r⟩ ht
  rw [mem_pocket] at ht
  change delta34 (height a w i j m - r - 4*(z-b)) = 0
  have h₁ : height a w i j m - r - 4*(z-b) = 0 := by
    unfold height
    omega
  rw [h₁]
  decide

/-- The exact correction is needed because the fourth equation subtracts a bill. -/
theorem facetFee (hg : Guards a w z p R y m) (hr : Rim a w z p R m)
    (ha : Hinge.allowed a w z p m = true)
    (hc : m+w ≤ a+p+1) (ht : m+w ≤ a+2*z+4) (hs : m+w+y ≤ a+4*z)
    (hp : packed36 w z p R m = 36*(C:ℤ))
    (hv : Hinge.value a w z p m = 12*((c+C+fastLine a w y m:ℕ):ℤ)) :
    bill a w z p R (a+w-y) m = c := by
  have h := Hinge.bill_value (Hinge.allowed_scope ha)
  rw [no_tail hc,facetNoTrim ht,hv,fastLine_eq] at h
  have h₁ := balance hr
  rw [reindex hr] at h₁
  rw [packed_eq] at hp
  have h₂ := delta hr
  rw [flat,charge_sum hg,split_gain,facetNoSurplus hs] at h₂
  omega

theorem facetBound [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144)
    (hz : z ≤ l) (hb : bill a w z p R L m = c) (hv : volume a w z p R L d n = C)
    (hu : 262144*c+N ≤ C) :
    N ≤ finrank k (vault pin msg m a w l d n) := by
  have h := facetEstimate pin msg hz a w p R L m d n
  rw [hi,hb,hv] at h
  omega

end Aster71.Bevel.Tilt
end
