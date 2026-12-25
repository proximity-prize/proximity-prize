-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky109

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
theorem slot_order (P : Panel) (F : Polynomial L) (z : L) (n : ℕ)
    (hh : ∀ j < n, Polynomial.X^(n-j) ∣ sample F z ((parts 2 P).coeff j)) :
    Polynomial.X^n ∣ sample F z P := by
  conv_rhs => rw [← parts_at 2 P,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow]
  have hX : sample F z (MvPolynomial.X 2) = Polynomial.X := insert_X ..
  rw [hX]
  by_cases hj : j < n
  · have hd := mul_dvd_mul (hh j hj) (dvd_refl (Polynomial.X^j))
    rw [← pow_add,Nat.sub_add_cancel hj.le] at hd
    exact hd
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
theorem Chip.order (C : Chip f Γ R E r) {x : box B 0 S h} (y : K) (hy : y ∈ Γ)
    (hx : C.siteMap B S m v h x = 0) :
    (Polynomial.X - Polynomial.C R.α)^((if R.hit (f y) (label y) then m else 0)+v*r) ∣
      sample (f y) (label y) x.val := by
  apply Sheet.remove_taylor
  rw [← moved]
  apply slot_order
  intro j hj
  have hj' : j < m+v*r := by split at hj <;> omega
  have hd := C.test_zero (l := m+v*r-j) (k := v*r-j) (x := x) (j := j)
    (congrFun hx ⟨j,hj'⟩)
  have hs := map_dvd (sample (delta R (f y) (label y)) (label y)) hd
  rw [piece,map_mul,map_pow,map_pow,show sample (delta R (f y) (label y)) (label y)
    uVar = delta R (f y) (label y) from insert_U ..] at hs
  split
  next hh =>
    exact dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ((at_zero ..).mpr hh) _) _) hs
  next hh =>
    rw [zero_add]
    have hr : 0 < r := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn,hh] at hj
    exact dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (C.miss y hy hr hh) _) _) hs
variable {D : I → ℕ}
abbrev SiteTable (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :=
  ∀ i, (T i).Site B S m v
def report (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v h : ℕ) :
    box B 0 S h →ₗ[L] SiteTable T B S m v :=
  LinearMap.pi fun i => (T i).siteMap B S m v h
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 180000
instance Chip.site_free (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Free L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
instance Chip.site_finite (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Finite L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Finite L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
theorem table_rank (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    finrank L (SiteTable T B S m v) = ∑ i, Chip.siteFee (D i) E B S m v := by
  let _ : ∀ i : I, Module.Free L ((T i).Site B S m v) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_congr rfl (fun i _ => (T i).site_rank ..)
theorem table_solves (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    {x : box B 0 S h} (hn : x.val ≠ 0) (hx : report T B S m v h x = 0)
    (hh : h ≤ m*target + v*∑ i, D i) : Solves f Γ x.val := by
  intro y hy
  by_contra hs
  have hz i := (T i).order (m:=m) (v:=v) y hy (x:=x) (congrFun hx i)
  have hd := degree_floor hg.injective (hg.degree y hy) hs _ hz
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm,← mul_sum] at hd
  exact (box_caps x.property hn).2.2.2.not_ge
    ((hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m (hg.hits y hy)) _)).trans hd)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
def pureFee (r s B l k : ℕ) :=
  s*(B+1) - (s-k)*(B+1-(l+k*(2-r)))
def pureSite (r s B m v : ℕ) :=
  ∑ j ∈ range (m+v*r), pureFee r s B (m+v*r-j) (v*r-j)
theorem fee_scale (r s B l k E : ℕ) :
    Chip.fee r E B (s*E) l k ≤ pureFee r s B l k*E+B*(B+1) := by
  unfold Chip.fee pureFee
  rw [add_mul,← Nat.sub_mul,Nat.sub_mul (s*(B+1)),mul_right_comm s E,
    mul_right_comm (s-k) E]
  omega
theorem site_scale (hr : r ≤ 2) (hs : pureSite r s B m v ≤ a+b*r) (E : ℕ) :
    Chip.siteFee r E B (s*E) m v ≤ (a+b*r)*E+(m+2*v)*(B*(B+1)) := by
  unfold Chip.siteFee
  refine (sum_le_sum (s:=range (m+v*r)) (fun j _ => fee_scale r s B (m+v*r-j) (v*r-j) E)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_range]
  have := Nat.mul_le_mul_left v hr
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (by omega))
theorem site_total (hD : ∀ i, D i ≤ 2)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r) (E : ℕ) :
    ∑ i, Chip.siteFee (D i) E B (s*E) m v ≤
      (sites*a+b*∑ i,D i)*E + sites*((m+2*v)*(B*(B+1))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => site_scale (hD i) (hs _ (hD i)) E)).trans ?_
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const_push hi,sum_const_push hi,← mul_sum]
theorem residual_room (hf : 10000 ≤ E)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 10000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hd : c ≤ l) :
    (sites*a+b*l)*E+sites*((m+2*v)*(B*(B+1))) <
      s*E*layers B 0 (m*target+v*l) := by
  have h₀ : sites*((m+2*v)*(B*(B+1))) < n*E :=
    he.trans_le (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hf)
  have h₁ : d₀*weights B 0 ≤ cols B 0*(m*target+v*c) := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at ht
    omega
  rw [Nat.mul_sub,Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h₁)] at hh
  have h₂ := Nat.mul_le_mul_right (l-c) hz
  have h₃ := Nat.mul_le_mul_left s (Miss.layer_floor B 0 (m*target+v*l))
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₄ : sites*a+b*l+n ≤ s*layers B 0 (m*target+v*l) := by
    rw [mul_add (cols B 0),mul_add s] at hh h₃
    rw [← mul_assoc (cols B 0) v,← mul_assoc s _ c,← mul_assoc s _ v] at hh
    rw [mul_add s,← mul_assoc (cols B 0) v,← mul_assoc s _ l,← mul_assoc s _ v] at h₃
    have hd' := Nat.mul_le_mul_left (s*cols B 0*v) hd
    omega
  rw [mul_right_comm s E]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h₄)
  rw [add_mul _ n]
  exact Nat.add_lt_add_left h₀ _
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyReg -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
instance table_finite (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    Module.Finite L (SiteTable T B S m v) := by
  unfold SiteTable
  infer_instance
theorem choices {M : Type} [AddCommMonoid M] [Module L M] [Module.Finite L M]
    (F : box B 0 S h →ₗ[L] M) (hc : finrank L M < finrank L (box B 0 S h)) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ F x = 0 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup L
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hc)
  exact ⟨x,fun he => hn (Subtype.ext he),hx⟩
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 300000
theorem table_choose (T : ∀ i, Chip f Γ (A i) E (D i))
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ report T B S m v h x = 0 := by
  exact @choices B S h (SiteTable T B S m v) inferInstance _
    (table_finite T B S m v) (report T B S m v h)
    ((table_rank T B S m v).trans_lt (hc.trans_eq (box_rank B 0 S h).symm))
theorem residual_test (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hB : 2 ≤ B) (hd : B ≤ 451)
    (hh : h ≤ m*target+v*∑ i, D i)
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    10000*Γ.card ≤ 10000*B + 10000*(S+B) + 89000*(B-1)*(S+B) := by
  obtain ⟨x,hne,hx⟩ := table_choose T hc
  obtain ⟨hu,hv,he,_⟩ := box_caps x.property hne
  exact hg.values (Subset.refl _) hne (Nat.eq_zero_of_le_zero hv) ((degree0 _).trans hu)
    he.le hB hd (table_solves (x := x) (m := m) (v := v) T hg hne hx hh)
theorem residual_price (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 10000 ≤ E) (hB : 2 ≤ B) (hd : B ≤ 451)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 10000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hc : c ≤ ∑ i, D i) :
    10000*Γ.card ≤ 10000*B + 10000*(s*E+B) + 89000*(B-1)*(s*E+B) :=
  residual_test T hg hB hd le_rfl ((site_total hD hs E).trans_lt (residual_room hf ht he hh hz hc))
theorem pure_31 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 10000 ≤ E) (hc : 174500 ≤ ∑ i, D i) :
    Γ.card ≤ 13825*E := by
  have hs : ∀ r ≤ 2, pureSite r 51 31 17 7 ≤ 7803+9065*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 900000) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
theorem pure_90 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 10000 ≤ E) (hc : 155000 ≤ ∑ i, D i) :
    Γ.card ≤ 301400*E := by
  have hs : ∀ r ≤ 2, pureSite r 380 90 50 20 ≤ 484500+542470*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 100000000) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem trunc_line (h : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*(h-x) ≤ a*(h-lo)+b*(h-hi) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,hh,add_mul]
  omega
theorem layers_line (B w h k : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*layers B w (h-(k+x)) ≤ a*layers B w (h-(k+lo)) + b*layers B w (h-(k+hi)) := by
  unfold layers
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add,
    show h-(k+x)-d₀*i = h-k-d₀*i-x by omega,
    show h-(k+lo)-d₀*i = h-k-d₀*i-lo by omega,
    show h-(k+hi)-d₀*i = h-k-d₀*i-hi by omega]
  exact Nat.mul_le_mul_left _ (trunc_line _ hh)
theorem line_lift (B w h k : ℕ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h₀ : a*lo + b*layers B w (h-(k+lo)) + c ≤ z)
    (h₁ : a*hi + b*layers B w (h-(k+hi)) + c ≤ z) :
    a*x + b*layers B w (h-(k+x)) + c ≤ z := by
  by_cases he : lo = hi
  · rwa [show x = lo by omega]
  let u := hi-x
  let v := x-lo
  have hv : 0 < u+v := by unfold u v;omega
  have hm : (u+v)*x = u*lo+v*hi := by
    conv_rhs => rw [show hi = x+u by unfold u;omega, mul_add v,← add_assoc,
      mul_comm v u, add_right_comm (u*lo),← mul_add, show lo+v = x by unfold v;omega]
    rw [add_mul]
  have hf := layers_line B w h k hm
  obtain hh := Nat.add_le_add (Nat.mul_le_mul_left u h₀) (Nat.mul_le_mul_left v h₁)
  apply Nat.le_of_mul_le_mul_left _ hv
  refine le_trans ?_ ((add_mul u v z).symm ▸ hh : _ ≤ (u+v)*z)
  rw [mul_add (u+v),mul_add (u+v),mul_left_comm (u+v) a,hm,mul_left_comm (u+v) b]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left b hf) _) _) ?_
  exact le_of_eq (by ring)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyBlend -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem mix_width (he : e ≤ E) (hs : 1 ≤ k) (hE : 5000000 ≤ E)
    (hl : (k-1)*a+k*b+c ≤ k*d+(k-1)*y)
    (hh : k*a+k*b+c ≤ k*d+k*y)
    (hc : B*(b+y) < c*5000000) :
    (k*E-e)*a+(k*E+B)*b < k*E*d+(k*E-e-B)*y := by
  have hm := Nat.add_le_add (Nat.mul_le_mul_left e hl) (Nat.mul_le_mul_left (E-e) hh)
  have hm' : (k*E-e)*a+k*E*b+c*E ≤ k*E*d+(k*E-e)*y := by
    have ha : e*(k-1)+(E-e)*k=k*E-e := by
      rw [Nat.mul_sub,Nat.sub_mul,mul_one,mul_comm E k]
      have h₁ := Nat.mul_le_mul_left e hs
      rw [mul_one] at h₁
      have h₂ := Nat.mul_le_mul_right k he
      rw [mul_comm E k] at h₂
      omega
    have hf : e*k+(E-e)*k=k*E := by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]
    conv_lhs => rw [← ha, ← hf, show c*E = e*c+(E-e)*c by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]]
    conv_rhs => rw [← ha, ← hf]
    convert hm using 1 <;> ring
  have h₀ := hc.trans_le (Nat.mul_le_mul_left c hE)
  rw [mul_add] at h₀
  rw [add_mul,Nat.sub_mul (k*E-e) B]
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRay -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
def extra (d y a : ℕ) := (d-y-a)*d₀
def limit (d y a : ℕ) := (d-a)*sites - extra d y a
structure Fare where
  base : ℕ
  cost : ℕ
  rho : ℕ
structure Rule where
  d : ℕ
  y : ℕ
  a : ℕ
  cap : ℕ
  B : ℕ
  w : ℕ
  m : ℕ
  s : ℕ
  lo : ℕ
  hi : ℕ
  lower : Fare
  upper : Fare
namespace Rule
variable (R : Rule)
def h := R.m*target
def n := R.y*R.B+(R.d-R.y)*R.w
def columns := layers R.B R.w R.h
def left (x : ℕ) := layers (R.B-R.d) (R.w-R.y) (R.h-(R.d*d₀+x))
def full := sites*area R.B R.w R.m
def sub := sites*area (R.B-R.d) (R.w-R.y) R.m
def margin := R.B*(R.full+R.sub)/5000000+1
def slot (T : Fare) (u j : ℕ) : Prop :=
  1000*(R.s*area R.B R.w R.m) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*area (R.B-R.d) (R.w-R.y) (R.m-j))
def edge (T : Fare) (u x : ℕ) : Prop :=
  T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*R.margin) ≤
      1000*(R.s*R.columns)
def good (T : Fare) (u : ℕ) : Prop :=
  (∀ j ≤ R.d+R.y, R.slot T u j) ∧ R.edge T u R.lo ∧ R.edge T u R.hi
def regular (z : ℕ) : Prop :=
  R.d ≤ R.B ∧ R.y ≤ R.w ∧ 1 ≤ R.s ∧ 2 ≤ R.n ∧ R.n ≤ 451 ∧
  10000*R.n + 10000*R.n + 89000*(R.n-1)*R.n ≤ 10000*5000000 ∧
  10000*(R.y*R.s+R.w) + 89000*(R.n-1)*(R.y*R.s+R.w) + 10000 ≤ 10000*z
structure Checked (z : ℕ) : Prop where
  valid : R.regular z
  low : R.good R.lower (R.s-1)
  high : R.good R.upper R.s
variable {R} {T : Fare}
theorem good.interior (hc : R.good T u)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) : R.edge T u x :=
  line_lift (R.B-R.d) (R.w-R.y) R.h (R.d*d₀) hlo hhi hc.2.1 hc.2.2
theorem good.upper_bound (hc : R.good T u)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    u*R.left x+R.s*R.full+R.margin ≤ R.s*R.columns+u*savings q R.d R.y R.B R.w R.m := by
  have hs := sum_le_sum (s:=univ) (fun i _ => hc.1 _ (hq i))
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_const_push hi,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_push hi,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have he := hc.interior hlo hhi
  unfold edge at he
  have hk' := Nat.mul_le_mul_left T.cost hk
  rw [mul_add] at hk'
  have hr' := Nat.mul_le_mul_left T.rho hr
  rw [mul_left_comm sites 1000,mul_left_comm sites R.s] at hs
  rw [mul_assoc 1000 u] at he
  unfold full savings
  omega
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRing -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
theorem savings_sub (q : I → ℕ) (R : Rule) :
    savings q R.d R.y R.B R.w R.m ≤ R.sub := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [savings,sub,← sum_const_push hi]
  exact sum_le_sum fun i _ => Plan.area_mono (Nat.sub_le _ _)
theorem below_margin (R : Rule) (q : I → ℕ) :
    R.B*(R.full+savings q R.d R.y R.B R.w R.m) < R.margin*5000000 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left R.B (Nat.add_le_add_left (savings_sub q R) _)) ?_
  unfold margin
  omega
theorem Checked.pays (hc : R.Checked z)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E) :
    budget P q R.d R.y R.B R.w R.m (R.s*E) := by
  have hh := mix_width he hc.valid.2.2.1 hE (hc.low.upper_bound hq hr hk hlo hhi)
    (hc.high.upper_bound hq hr hk hlo hhi) (R.below_margin q)
  exact lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (layers_mono (Nat.sub_le_sub_left hx R.h))) _) hh
theorem regular.price (hr : R.regular z) (hE : 5000000 ≤ E)
    (hc : let t := R.y*(R.s*E)+R.w*E+R.n
          10000*k ≤ 10000*R.n+10000*t+89000*(R.n-1)*t) :
    k ≤ z*E := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := hr
  have hh := Nat.mul_le_mul_right E hb
  have he := ha.trans (Nat.mul_le_mul_left 10000 hE)
  rw [add_mul,add_mul,mul_assoc 10000,mul_assoc _ (R.y*R.s+R.w),
    mul_assoc 10000 z,add_mul,mul_assoc R.y] at hh
  dsimp only at hc
  rw [mul_add 10000 _ R.n,mul_add _ _ R.n] at hc
  omega
theorem Checked.apply (hc : R.Checked z) (hg : GridData A f Γ)
    (hi : Irreducible P) (hu : jdeg P = R.d) (hv : degreeOf 1 P = R.y)
    (hy : 0 < R.y) (hh : Exact A P q) (hz : Solves f Γ P)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E) :
    Γ.card ≤ z*E := by
  have h := hc.valid
  exact h.price hE (reach hg hi hu hv hy hh hz he h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    (hc.pays hq hr hk hlo hhi hx he hE))
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
open Deck.Adjust.Round
def slotTest (R : Rule) (T : Fare) (u j : ℕ) : Bool :=
  decide (1000*(R.s*rows R.w R.m (R.B+1)) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*rows (R.w-R.y) (R.m-j) (R.B-R.d+1)))
def edgeTest (R : Rule) (T : Fare) (u x : ℕ) : Bool :=
  let b := rows R.w R.m (R.B+1)
  let w := rows (R.w-R.y) R.m (R.B-R.d+1)
  let k := R.B*(sites*b+sites*w)/5000000+1
  decide (T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*k) ≤
      1000*(R.s*R.columns))
def test (R : Rule) (T : Fare) (u : ℕ) : Bool :=
  (List.range (R.d+R.y+1)).all (R.slotTest T u) && R.edgeTest T u R.lo && R.edgeTest T u R.hi
theorem edge_test {T : Fare} (hc : R.edgeTest T u x) : R.edge T u x := by
  rw [edgeTest] at hc
  simpa only [edge,margin,full,sub,quick] using of_decide_eq_true hc
theorem by_test {T : Fare} (hc : R.test T u) : R.good T u := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at hc
  refine ⟨?_,edge_test hc.1.2,edge_test hc.2⟩
  intro j hj
  have hh := hc.1.1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [slotTest] at hh
  simpa only [slot,quick] using of_decide_eq_true hh
theorem by_tests (hv : R.regular z)
    (h₁ : R.test R.lower (R.s-1)) (h₂ : R.test R.upper R.s) : R.Checked z :=
  ⟨hv,by_test h₁,by_test h₂⟩
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyDuo -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c220 : Rule := ⟨2,2,0,174500,29,7,22,10,0,524288,⟨5051396,1293604,271198⟩,⟨3892662,1437338,301331⟩⟩
theorem c220_ok : c220.Checked 14450 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c320 : Rule := ⟨3,2,0,174500,33,7,25,7,0,655361,⟨5128834,955166,484834⟩,⟨3603639,1114361,565639⟩⟩
theorem c320_ok : c320.Checked 14450 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321a : Rule := ⟨3,2,1,174500,32,7,24,8,0,350000,⟨5954134,1107866,202067⟩,⟨4669866,1266134,230933⟩⟩
theorem c321a_ok : c321a.Checked 14450 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321b : Rule := ⟨3,2,1,174500,32,7,24,8,350001,524288,⟨7020000,42000,735000⟩,⟨5888000,48000,840000⟩⟩
theorem c321b_ok : c321b.Checked 14450 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTri -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c330 : Rule := ⟨3,3,0,155000,47,14,36,38,0,786432,⟨65819155,16803423,3142288⟩,⟨60180860,17257570,3227215⟩⟩
theorem c330_ok : c330.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c430 : Rule := ⟨4,3,0,155000,47,12,36,35,0,917505,⟨61838248,12705876,5654124⟩,⟨56965844,13079578,5820422⟩⟩
theorem c430_ok : c430.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c431 : Rule := ⟨4,3,1,155000,47,12,35,35,0,786432,⟨67033443,12463279,2268360⟩,⟨62715308,12829846,2335077⟩⟩
theorem c431_ok : c431.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c440 : Rule := ⟨4,4,0,155000,47,12,36,21,0,1048576,⟨50130084,6729972,1225014⟩,⟨45811588,7066471,1286264⟩⟩
theorem c440_ok : c440.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTall -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c530 : Rule := ⟨5,3,0,155000,112,25,83,29,0,1048578,⟨331003508,60222164,0⟩,⟨271168132,62372956,0⟩⟩
theorem c530_ok : c530.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c531 : Rule := ⟨5,3,1,155000,112,25,83,29,0,917505,⟨347433996,60544002,25107998⟩,⟨288185426,62706287,26004713⟩⟩
theorem c531_ok : c531.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyHigh -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c532a : Rule := ⟨5,3,2,155000,103,23,76,33,0,601500,⟨316580000,79968000,0⟩,⟨271227000,82467000,0⟩⟩
theorem c532a_ok : c532a.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c532b : Rule := ⟨5,3,2,155000,103,23,76,33,601501,786432,⟨364133340,56191330,11888335⟩,⟨320266380,57947310,12259845⟩⟩
theorem c532b_ok : c532b.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyEnd -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c540 : Rule := ⟨5,4,0,155000,47,11,35,19,0,1179649,⟨43632311,5062563,2137437⟩,⟨39980549,5343817,2256183⟩⟩
theorem c540_ok : c540.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c541 : Rule := ⟨5,4,1,155000,75,19,56,29,0,1048576,⟨188935140,26978287,4878856⟩,⟨171084610,27941797,5053101⟩⟩
theorem c541_ok : c541.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
def Small (d y : ℕ) : Prop :=
  (y=2 ∧ 2 ≤ d ∧ d ≤ 3) ∨ (3 ≤ y ∧ y ≤ 4 ∧ y ≤ d ∧ d ≤ 5)
def cap (y : ℕ) := if y = 2 then 174500 else 155000
def charge (y : ℕ) := if y = 2 then 14450 else 385000
theorem choose_rule (hs : Small d y) (ha : a+y ≤ d) (hx : x ≤ limit d y a) :
    ∃ R : Rule, R.Checked (charge y) ∧ R.d = d ∧ R.y = y ∧ R.a = a ∧
      R.cap = cap y ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  unfold Small at hs
  have hy : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hy with rfl | rfl | rfl
  · have h₀ : (d = 2 ∧ a = 0) ∨ (d = 3 ∧ a = 0) ∨ (d = 3 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c220,Rule.c220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c320,Rule.c320_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 350000
      · exact ⟨Rule.c321a,Rule.c321a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c321b,Rule.c321b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 3 ∧ a = 0) ∨ (d = 4 ∧ a = 0) ∨ (d = 4 ∧ a = 1) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) ∨ (d = 5 ∧ a = 2) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c330,Rule.c330_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c430,Rule.c430_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c431,Rule.c431_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c530,Rule.c530_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c531,Rule.c531_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 601500
      · exact ⟨Rule.c532a,Rule.c532a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c532b,Rule.c532b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 4 ∧ a = 0) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c440,Rule.c440_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c540,Rule.c540_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c541,Rule.c541_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPiece -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem height_ge (P : Panel) : jdeg P*d₀ ≤ ht P := by
  by_contra! h
  have he : jdeg P ≤ jdeg P - 1 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  unfold d₀ at h
  omega
theorem cost_cap (hq : ∀ i, q i ≤ d+y) (ha : a+y ≤ d) :
    ∑ i, cost a y (q i) ≤ (d-a)*sites := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [mul_comm,← sum_const_push hi]
  refine sum_le_sum fun i _ => ?_
  have := hq i
  unfold cost
  omega
theorem level_arithmetic (ha : a+y ≤ d) {L T : ℕ}
    (hh : T ≤ L-d₀*(a+y)) (hx : d*d₀ ≤ L) (hc : T ≤ (d-a)*sites) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ L ∧ T ≤ x+extra d y a := by
  refine ⟨min (L-d*d₀) (limit d y a),min_le_right ..,?_,?_⟩
  · exact (Nat.add_le_add_left (min_le_left ..) _).trans (Nat.add_sub_of_le hx).le
  unfold limit extra d₀ at *
  omega
theorem cost_level (ha : a+y ≤ d) (hq : ∀ i, q i ≤ d+y)
    (hh : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) (hu : jdeg P = d) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ ht P ∧
      ∑ i, cost a y (q i) ≤ x+extra d y a := by
  have hx := height_ge P
  rw [hu] at hx
  exact level_arithmetic ha hh hx (cost_cap hq ha)
theorem via_rule (hg : GridData A f Γ) (hi : Irreducible P) (hs : Small d y)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : ∑ i, rho d y (q i) ≤ cap y)
    (ha : a+y ≤ d) (hk : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) :
    Γ.card ≤ charge y*E := by
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose_rule hs ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (hy.trans_eq hy'.symm) hh hz ?_ ?_ ?_ hlo hhi ?_ he hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd
theorem via_chip (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P+d ≤ E) (hE : 5000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : cap y ≤ ∑ i, rho d y (q i)) :
    Γ.card ≤ charge y*E := by
  let D i := rho d y (q i)
  let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
    Classical.choice (make_chip hi hu.le hv hy he hz (hh.vanish i))
  have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
  unfold cap at hr
  unfold charge
  split
  next he =>
    rw [ite_eq_left he] at hr
    exact (pure_31 T hg hD (by omega) hr).trans (Nat.mul_le_mul_right _ (by decide))
  next he =>
    rw [ite_eq_right he] at hr
    exact (pure_90 T hg hD (by omega) hr).trans (Nat.mul_le_mul_right _ (by decide))
theorem piece (hg : GridData A f Γ) (hi : Irreducible P)
    (hs : Small (jdeg P) (degreeOf 1 P))
    (he : degreeOf 3 P+jdeg P ≤ E) (hE : 5000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ charge (degreeOf 1 P)*E := by
  have hy : 0 < degreeOf 1 P := by unfold Small at hs; omega
  by_cases hs' : Γ.card ≤ 10*E+30
  · unfold charge
    split <;> omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi le_rfl hy
  rcases le_total (cap (degreeOf 1 P)) (∑ i, rho (jdeg P) (degreeOf 1 P) (q i)) with hr|hr
  · exact via_chip hg hi rfl rfl hy he hE hh hz hq hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero rfl (Nat.le_of_add_right_le he)
    (not_le.mp hs')
  exact via_rule hg hi hs rfl rfl hy (Nat.le_of_add_right_le he) hE hh hz hq hr ha hk
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
open Switch
variable {J : Switch} {n : ℕ}
theorem rev_spec (h : J.Base) : J.rev.map2.Respects inc J.back := by
  refine ⟨fun a => (h.back_spec.ground a).symm,h.back_spec.x.symm,h.back_spec.z.symm,?_,?_⟩
  · change inc (J.B * uVar + -J.G) = inc J.F * J.back uVar
    rw [back_u,backU,map_add,map_mul,map_neg,← sub_eq_add_neg,mul_div_cancel₀ _ (inc_ne h.fn)]
  · change inc (J.F * (pderiv 2 J.B * uVar + J.B * vVar + pderiv 2 (-J.G)) -
      pderiv 2 J.F * (J.B * uVar + -J.G)) = inc J.F ^ 2 * J.back vVar
    rw [back_v,backV,backU]
    simp only [map_sub,map_add,map_mul,map_neg]
    have hf := inc_ne h.fn
    field_simp
    ring
theorem recover (h : J.Base) (hx : jdeg P+degreeOf 1 P ≤ n) :
    J.rev.map2.lift n (J.map2.lift n P) = J.F^n * (J.B^n * P) := by
  apply IsFractionRing.injective Panel FieldP
  have he := h.base_linear
  have hx' : jdeg (J.map2.lift n P)+degreeOf 1 (J.map2.lift n P) ≤ n :=
    (Nat.add_le_add (he.jet n P) (he.slope n P)).trans hx
  change inc _ = inc _
  rw [(rev_spec h).read hx',h.back_spec.read hx,map_mul,map_mul,map_pow,map_pow]
  change inc J.F ^ n * (J.back J.B^n * inc P) = _
  rw [fixed_base _ h.b]
theorem exact_slope (h : J.Base) (hn : P ≠ 0) (hx : jdeg P+degreeOf 1 P ≤ n) :
    degreeOf 1 (J.map2.lift n P) = degreeOf 1 P := by
  apply le_antisymm (h.base_linear.slope _ _)
  refine le_trans ?_ (h.revBase.base_linear.slope n _)
  rw [recover h hx,degreeOf_mul_eq (pow_ne_zero _ h.fn)
    (mul_ne_zero (pow_ne_zero _ h.bn) hn),degreeOf_mul_eq (pow_ne_zero _ h.bn) hn]
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLawRow -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
namespace LawRow
abbrev vLaw : Law := MvPolynomial.X 1
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Law} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Law) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Law} (F : Law) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Law} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Law) (i : Cells w y) : Law :=
  match i with
  | .inl a => vLaw^a.val*P
  | .inr a => vLaw^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Law) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Law :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Law) (n : ℕ) : degreeOf 1 (vLaw^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vLaw]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vLaw^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vLaw) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Law, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
def collapse (u : Fin n → Law) := ∑ i, u i * vLaw^i.val
theorem read_collapse {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Law →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vLaw ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Law) (i : Cells w y) : Law := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vLaw^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem seed_bound (i j : Cells w y) :
    degreeOf 2 (mat P Q w y i j) ≤ degreeOf 2 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vLaw,degreeOf_X_of_ne]
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : XField →+* Law),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem term_raw (c : Law → ℕ) (P Q : Law) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_V (P Q : Law) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 2 P ≤ n) (hq : degreeOf 2 Q ≤ m) :
    degreeOf 2 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 2 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end LawRow
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyAffine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
abbrev FieldL := FractionRing Law
abbrev readLaw := algebraMap Law FieldL
abbrev scalar : XField →+* FieldL := readLaw.comp MvPolynomial.C
def symbol (i : Fin 4) := readLaw (MvPolynomial.X i)
abbrev read : Panel →+* FieldL := readLaw.comp embed
theorem readLaw_ne (h : H ≠ 0) : readLaw H ≠ 0 :=
  (map_ne_zero_iff readLaw (IsFractionRing.injective ..)).mpr h
theorem read_ne (h : P ≠ 0) : read P ≠ 0 := readLaw_ne (embed_ne h)
theorem read_u : read uVar = symbol 0 := by rw [read,RingHom.comp_apply,embed_U]; rfl
theorem read_v : read vVar = symbol 1 := by rw [read,RingHom.comp_apply,embed_V]; rfl
theorem read_z : read zVar = symbol 3 := by rw [read,RingHom.comp_apply,embed_Z]; rfl
def lawAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 2,symbol 3]
def seedAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 3,symbol 3^p]
def panelAt (u v : FieldL) : Panel →+* FieldL := (lawAt u v).comp embed
@[simp] theorem lawAt_C (u v : FieldL) (a : XField) :
    lawAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem lawAt_X (u v : FieldL) (j : Fin 4) :
    lawAt u v (MvPolynomial.X j) = ![u,v,symbol 2,symbol 3] j := eval₂Hom_X' ..
@[simp] theorem seedAt_C (u v : FieldL) (a : XField) :
    seedAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem seedAt_X (u v : FieldL) (j : Fin 4) :
    seedAt u v (MvPolynomial.X j) = ![u,v,symbol 3,symbol 3^p] j := eval₂Hom_X' ..
theorem panelAt_u (u v : FieldL) : panelAt u v uVar = u := by
  rw [panelAt,RingHom.comp_apply,embed_U,lawAt_X]; rfl
theorem panelAt_v (u v : FieldL) : panelAt u v vVar = v := by
  rw [panelAt,RingHom.comp_apply,embed_V,lawAt_X]; rfl
theorem panelAt_x (u v : FieldL) : panelAt u v xVar = read xVar := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_X,lawAt_C];rfl
theorem panelAt_z (u v : FieldL) : panelAt u v zVar = read zVar := by
  rw [panelAt,RingHom.comp_apply,embed_Z,lawAt_X,read_z];rfl
theorem panelAt_C (u v : FieldL) (a : L) : panelAt u v (MvPolynomial.C a) = read (MvPolynomial.C a) := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_C,lawAt_C];rfl
theorem panelAt_fixed (u v : FieldL) (hp : jdeg P = 0) : panelAt u v P = read P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp only [map_mul,map_one,map_pow,panelAt_x,panelAt_z,panelAt_C]
end Line
end Tiny
end Pressure
end Quartz71
end
end
