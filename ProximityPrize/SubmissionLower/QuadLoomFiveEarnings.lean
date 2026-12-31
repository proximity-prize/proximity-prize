import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadJetAccount
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadJetAltitude
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d cap : ℕ} {J : ι → Finset κ}


theorem parallel_test (u : ℕ) (hu : u≤5) :
    u ≤ 734-52*u+52*(if u=4 then 1 else 0)+411*(if u=5 then 1 else 0) ∧
    734+52*(if u=4 then 1 else 0)+411*(if u=5 then 1 else 0) ≤ (734-52*u+52*(if u=4 then 1 else 0)+411*(if u=5 then 1 else 0))+(52*u) ∧
    1600*fee 5 1000 255 11391 (734-52*u+52*(if u=4 then 1 else 0)+411*(if u=5 then 1 else 0)) u ≤ 90188853342218112+19038503205938944*(if u=4 then 1 else 0)+4468220140169344*(if 4≤u then 1 else 0)+153068529044069430*(if u=5 then 1 else 0) := by
  interval_cases u <;> decide +kernel

theorem Budget.parallel (q:Budget I Γ J μ 5 H 120000) {h:ℕ}
    (hb:4*132162+h+(I.filter fun i=>4≤μ i).card≤H)
    (hc:5*132162+h≤H)
    (he:∀z∈Γ,50*(∑i∈J z,μ i)+49*(I.filter fun i=>μ i=4).card ≤
      50*(H+h+((J z).filter fun i=>μ i=4).card))
    (hh:∀z∈Γ,319*(I.filter fun i=>μ i=5).card≤320*((J z).filter fun i=>μ i=5).card) : False := by
  let f := fun i => 734-52*(μ i)+52*(if (μ i)=4 then 1 else 0)+411*(if (μ i)=5 then 1 else 0)
  let a : ℕ := (1600*(734*178305)+81536*(I.filter fun i => μ i=4).card+655545*(I.filter fun i => μ i=5).card-83200*(H+h))/1600
  have htst := fun i hi => parallel_test (μ i) (q.max i hi)
  have hfit : ∀ z∈Γ, a ≤ ∑ i∈J z,f i := by
    intro z hz
    have hx := Finset.sum_le_sum (s := J z) fun i hi => (htst i (q.sub z hz hi)).2.1
    change (∑ i ∈ J z, (734+52*(if (μ i)=4 then 1 else 0)+411*(if (μ i)=5 then 1 else 0))) ≤ ∑ i ∈ J z, (f i+(52*(μ i))) at hx
    simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hx
    have h₀ := he z hz
    have h₁ := hh z hz
    have hfreq := q.freq z hz
    unfold a
    omega
  have hwin := q.charge 1000 255 11391 a f Dp Dp Dp Dp
    Dp Dp (fun i hi => (htst i hi).1) hfit
  change H*24550921034010 + 1614237665784172735950 + a*233498126054 ≤ 1637779202516189184000 +
    ∑i∈I,fee 5 1000 255 11391 (f i) (μ i) at hwin
  have hcst := Finset.sum_le_sum (s := I) fun i hi => (htst i hi).2.2
  change (∑ i∈I, 1600*fee 5 1000 255 11391 (f i) (μ i)) ≤ ∑ i ∈ I, (90188853342218112+19038503205938944*(if (μ i)=4 then 1 else 0)+4468220140169344*(if 4≤(μ i) then 1 else 0)+153068529044069430*(if (μ i)=5 then 1 else 0)) at hcst
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hcst 
  have hlo := q.low
  have hcard := q.card
  unfold a at hwin
  omega

end Aster71.Plane.Cramer.Lens
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d cap : ℕ} {J : ι → Finset κ}


theorem independent_test (u : ℕ) (hu : u≤5) (P : Prop) [Decidable P] (hP : P → u=4) :
    u ≤ 585-17*u-16*(if 3≤u ∧ ¬P then 1 else 0)+44*(if P then 1 else 0)+487*(if u=5 then 1 else 0) ∧
    585+44*(if P then 1 else 0)+487*(if u=5 then 1 else 0) ≤ (585-17*u-16*(if 3≤u ∧ ¬P then 1 else 0)+44*(if P then 1 else 0)+487*(if u=5 then 1 else 0))+(17*u+16*(if 3≤u ∧ ¬P then 1 else 0)) ∧
    1600*fee 5 1000 255 11391 (585-17*u-16*(if 3≤u ∧ ¬P then 1 else 0)+44*(if P then 1 else 0)+487*(if u=5 then 1 else 0)) u ≤ 76769955633571264+16109502712717568*(if 4≤u then 1 else 0)+16109502712717568*(if P then 1 else 0)+181373171884335310*(if u=5 then 1 else 0) := by
  by_cases hp : P
  · subst_vars; have hu4 := hP hp; subst u; simp only [hp,not_true_eq_false,and_false,if_true,if_false]; decide +kernel
  · simp only [hp,not_false_eq_true,and_true,if_false]
    interval_cases u <;> decide +kernel

theorem Budget.independent (q:Budget I Γ J μ 5 H 120000) (R:Finset κ) {h:ℕ}
    (hs:R⊆I.filter fun i=>μ i=4)
    (hb:4*132162+h+(I.filter fun i=>4≤μ i).card≤H)
    (hf:∀z∈Γ,(∑i∈J z,μ i)≤H)
    (ht:∀z∈Γ,3*132162+h+(I.filter fun i=>4≤μ i).card+
      ((J z).filter fun i=>3≤μ i ∧ i∉R).card≤H)
    (he:∀z∈Γ,49*(R.card+5*132162)≤49*(H+h)+50*((J z).filter fun i=>i∈R).card)
    (hh:∀z∈Γ,319*(I.filter fun i=>μ i=5).card≤320*((J z).filter fun i=>μ i=5).card) : False := by
  let f := fun i => 585-17*(μ i)-16*(if 3≤(μ i) ∧ i∉R then 1 else 0)+44*(if i∈R then 1 else 0)+487*(if (μ i)=5 then 1 else 0)
  let a : ℕ := (1600*(585*178305)+25600*(3*132162+h+(I.filter fun i => 4≤μ i).card)+68992*(R.card+5*132162)+776765*(I.filter fun i => μ i=5).card-(52800*H+68992*(H+h)))/1600
  have htst := fun i hi => independent_test (μ i) (q.max i hi) (i∈R) (fun h => (mem_filter.mp (hs h)).2)
  have hfit : ∀ z∈Γ, a ≤ ∑ i∈J z,f i := by
    intro z hz
    have hx := Finset.sum_le_sum (s := J z) fun i hi => (htst i (q.sub z hz hi)).2.1
    change (∑ i ∈ J z, (585+44*(if i∈R then 1 else 0)+487*(if (μ i)=5 then 1 else 0))) ≤ ∑ i ∈ J z, (f i+(17*(μ i)+16*(if 3≤(μ i) ∧ i∉R then 1 else 0))) at hx
    simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hx
    have h₀ := hf z hz
    have h₁ := ht z hz
    have h₂ := he z hz
    have h₃ := hh z hz
    have hfreq := q.freq z hz
    unfold a
    omega
  have hwin := q.charge 1000 255 11391 a f Dp Dp Dp Dp
    Dp Dp (fun i hi => (htst i hi).1) hfit
  change H*24550921034010 + 1614237665784172735950 + a*233498126054 ≤ 1637779202516189184000 +
    ∑i∈I,fee 5 1000 255 11391 (f i) (μ i) at hwin
  have hcst := Finset.sum_le_sum (s := I) fun i hi => (htst i hi).2.2
  change (∑ i∈I, 1600*fee 5 1000 255 11391 (f i) (μ i)) ≤ ∑ i ∈ I, (76769955633571264+16109502712717568*(if 4≤(μ i) then 1 else 0)+16109502712717568*(if i∈R then 1 else 0)+181373171884335310*(if (μ i)=5 then 1 else 0)) at hcst
  simp only [sum_add_distrib, ← mul_sum,sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id] at hcst 
  have hR : (I.filter fun i => i∈R) = R := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp (hs h)).1,h⟩⟩
  rw [hR] at hcst
  have hlo := q.low
  have hcard := q.card
  unfold a at hwin
  omega

end Aster71.Plane.Cramer.Lens
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open Finset
open scoped Classical
variable {D B m n L p q t r j b h c δ : ℕ}
variable {κ ι : Type} {I : Finset κ} {Γ : Finset ι} {μ : κ → ℕ}
  {H d cap : ℕ} {J : ι → Finset κ}


end Aster71.Plane.Cramer.Lens
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

theorem derivative_eval (hp:weighted P N (H-N)) (hu:weighted U N H)
    (hn:N ≤ H) (hg:g.natDegree ≤ N) : (U.eval g-g.derivative*P.eval g).natDegree ≤ H := by
  apply (natDegree_sub_le ..).trans
  refine max_le (weighted_eval hu hg) ((natDegree_mul_le ..).trans ?_)
  have h := weighted_eval hp hg
  have h' := natDegree_derivative_le g
  omega

theorem Ratio.coeff_le (h:Ratio P Q β γ G) (hp:weighted P N (H-N))
    (hl:N ≤ H) (j:ℕ) (hj:G.coeff j≠0) :
    β.natDegree+(G.coeff j).natDegree+(j+1)*N ≤ H := by
  rw [h.hp] at hp
  have hg : (C β*G).coeff j≠0 := by rw [coeff_C_mul];exact mul_ne_zero h.den hj
  have hw := hp j hg
  rw [coeff_C_mul,natDegree_mul h.den hj] at hw
  rw [Nat.succ_mul]
  omega

theorem Ratio.third (h:Ratio P Q β γ G) : G.coeff 3≠0 := by
  rw [←h.deg,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro he;have := h.deg;rw [he,natDegree_zero] at this;omega)

theorem Ratio.eye_le (h:Ratio P Q β γ G) (hp:weighted P N (H-N))
    (hl:N ≤ H) (hg:g.natDegree ≤ N) :
    β.natDegree+(eye G g).natDegree+3*N ≤ H := by
  have ht:=h.coeff_le hp hl 3 h.third
  have hu : β.natDegree+(G.coeff 2).natDegree+3*N ≤ H := by
    by_cases hj:G.coeff 2=0
    · rw [hj,natDegree_zero];omega
    exact h.coeff_le hp hl 2 hj
  unfold eye
  have hx : (3:K[X]).natDegree=0 := by rw [←map_ofNat C 3,natDegree_C]
  have hz := natDegree_mul_le (p:=3*G.coeff 3) (q:=g)
  have ha := natDegree_mul_le (p:=3) (q:=G.coeff 3)
  have hb := natDegree_add_le (G.coeff 2) (3*G.coeff 3*g)
  omega

theorem Ratio.aligned (h:Ratio P Q β γ G) (hu:weighted U N H)
    (hu₅:U.coeff 5≠0) (he:(Aster71.Plane.Cramer.Pentagon.defect U V β γ).coeff 5=0) :
    5*N+β.natDegree ≤ H := by
  have hd := hu 5 hu₅
  unfold Aster71.Plane.Cramer.Pentagon.defect at he
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,sub_eq_zero] at he
  have hx := natDegree_le_of_dvd (h.reduce he) hu₅
  omega

theorem Ratio.distinct (h:Ratio P Q β γ G) (hu:weighted U N H)
    (hv:weighted V N H) (hN:5*N ≤ H) :
    5*N+((Aster71.Plane.Cramer.Pentagon.defect U V β γ).coeff 5).natDegree ≤ H+β.natDegree := by
  unfold Aster71.Plane.Cramer.Pentagon.defect
  rw [coeff_sub,coeff_C_mul,coeff_C_mul]
  have ha := natDegree_sub_le (γ*U.coeff 5) (β*V.coeff 5)
  have hb := natDegree_mul_le (p:=γ) (q:=U.coeff 5)
  have hc := natDegree_mul_le (p:=β) (q:=V.coeff 5)
  have hw (U:K[X][X]) (hw:weighted U N H) : (U.coeff 5).natDegree+5*N ≤ H := by
    by_cases hh:U.coeff 5=0
    · simpa [hh] using hN
    exact hw 5 hh
  have := h.eq
  have := hw U hu
  have := hw V hv
  omega

theorem Ratio.defect_eval (h:Ratio P Q β γ G) (hu:weighted U N H)
    (hv:weighted V N H) (hg:g.natDegree ≤ N) :
    ((Aster71.Plane.Cramer.Pentagon.defect U V β γ).eval g).natDegree ≤ H+β.natDegree := by
  rw [Aster71.Plane.Cramer.Pentagon.defect,eval_sub,eval_mul,eval_mul,eval_C,eval_C]
  have := h.eq
  have := weighted_eval hu hg
  have := weighted_eval hv hg
  have := natDegree_mul_le (p:=γ) (q:=U.eval g)
  have := natDegree_mul_le (p:=β) (q:=V.eval g)
  have := natDegree_sub_le (γ*U.eval g) (β*V.eval g)
  omega

end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

theorem Ratio.share (h:Ratio P Q β γ G) {j:ℕ}
    (hp:«X»^m ∣ (moved α r P).coeff j) (hq:«X»^m ∣ (moved α r Q).coeff j) :
    «X»^m ∣ (moved α r G).coeff j := by
  have step (β:K[X]) (hb:β.eval α≠0)
      (he:«X»^m∣(moved α r (C β*G)).coeff j) :
      «X»^m ∣ (moved α r G).coeff j := by
    have hrel : IsRelPrime «X» (taylor α β) := by
      apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
      rw [X_dvd_iff,taylor_coeff_zero]
      exact hb
    rw [_root_.map_mul,moved_cast,coeff_C_mul] at he
    exact hrel.pow_left.dvd_of_dvd_mul_left he
  rcases h.not_both α with h₁|h₂
  · exact step β h₁ (h.hp ▸ hp)
  exact step γ h₂ (h.hq ▸ hq)

theorem moved_top {j:ℕ} (hp:P.natDegree=j) :
    (moved α r P).coeff j=taylor α (P.coeff j) := by
  have hd : (P.map (taylorAlgHom α).toRingHom).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f:=(taylorAlgHom α).toRingHom) (taylor_injective α) P
  rw [moved_def,←hp,←hd,coeff_taylor_natDegree,leadingCoeff,hd,coeff_map]
  rfl

theorem eye_skip (hp:P.natDegree=3)
    (hs:«X»∣(moved α r P).coeff 2) (ht:«X»-C α∣P.coeff 3) (g:K[X]) :
    «X»-C α∣eye P g := by
  have he := eye_hit (m:=1) hp (by simpa using hs) (by simp) (show (C r).eval α=r by simp)
  rw [pow_one] at he
  rw [show eye P g=eye P (C r)+3*(P.coeff 3*(g-C r)) by unfold eye;ring]
  exact dvd_add he (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht _) _)

theorem defect_hit (h:Ratio P Q β γ G) (g:K[X])
    (hp:(«X»-C α)^m∣U.eval g-g.derivative*P.eval g)
    (hq:(«X»-C α)^m∣V.eval g-g.derivative*Q.eval g) :
    («X»-C α)^m ∣ (Aster71.Plane.Cramer.Pentagon.defect U V β γ).eval g := by
  have he := dvd_sub (dvd_mul_of_dvd_right hp γ) (dvd_mul_of_dvd_right hq β)
  rw [Aster71.Plane.Cramer.Pentagon.defect,eval_sub,eval_mul,eval_mul,eval_C,eval_C]
  have hh : γ*P.eval g=β*Q.eval g := by
    simpa [eval_mul] using congrArg (fun R:K[X][X]=>R.eval g) h.det
  convert he using 1
  linear_combination g.derivative * hh

end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

namespace Pent
open Koala29.Contact.Syl Pentagon
variable {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]} {m:ℕ}

theorem share_two (h:Ratio (polar k B) (twist (polar k B)) β γ G)
    {j:ℕ} (hp:∀n<m,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) n j=0) :
    «X»^m∣(moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) G).coeff j := by
  apply h.share
  · rw [X_pow_dvd_iff]
    intro n hn
    rw [drift_pick,hp n hn,map_zero]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [twist_pick,hp n hn,map_zero,map_zero]

theorem pay_three (h:Ratio (polar k B) (twist (polar k B)) β γ G)
    (ht:mc («X»-C ξ)^m ∣ tube ξ r (law A B)) (hm:4 ≤ m) :
    «X»-C (Aster71.Plane.Cramer.incl k ξ)∣G.coeff 3 := by
  have hs := share_two (m:=1) (j:=3) h (ξ:=ξ) (r:=r) (fun i hi=>by
    rw [show i=0 by omega]
    exact (origin_coeffs ht).2.1 _ (by omega))
  rw [moved_top h.deg] at hs
  simpa only [pow_one] using uncenter hs

theorem pay_eye (h:Ratio (polar k B) (twist (polar k B)) β γ G)
    (ht:mc («X»-C ξ)^m ∣ tube ξ r (law A B)) (f:(Frozen k)[X])
    (t:Prop) [Decidable t] (hh:t → f.eval (Aster71.Plane.Cramer.incl k ξ)=Aster71.Plane.Cramer.incl k r)
    (h3:t → 3 ≤ m) (h4:t → m=4 → Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3=0) :
    («X»-C (Aster71.Plane.Cramer.incl k ξ))^((if 4 ≤ m then 1 else 0)+(if t then 1 else 0)) ∣ eye G f := by
  have he (hl:3 ≤ m) : «X»∣(moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) G).coeff 2 := by
    have hs := share_two (m:=1) (j:=2) h (ξ:=ξ) (r:=r) (fun i hi=>by
      rw [show i=0 by omega]
      exact (origin_coeffs ht).2.1 _ (by omega))
    rwa [pow_one] at hs
  by_cases h5:4 ≤ m
  · rw [if_pos h5]
    have hp := pay_three h ht h5
    by_cases hy:t
    · rw [if_pos hy]
      apply eye_hit h.deg _ (by simpa using hp) (hh hy)
      apply share_two h
      intro i hi
      obtain ⟨ha,hb,hd⟩ := origin_coeffs ht
      rcases (by omega : i=0 ∨ i=1) with rfl|rfl
      · exact hb 2 (by omega)
      rw [hd 2 (by omega)]
      by_cases hm:m=4
      · exact h4 hy hm
      exact ha _ (by omega)
    rw [if_neg hy,add_zero,pow_one]
    exact eye_skip h.deg (he (by omega)) hp _
  rw [if_neg h5]
  by_cases hy:t
  · rw [if_pos hy,zero_add]
    exact eye_hit h.deg (by simpa using he (h3 hy)) (by simp) (hh hy)
  simp [hy]

theorem twist_eval (P:(Frozen k)[X][X]) (g:k[X]) :
    (twist P).eval (g.map (Aster71.Plane.Cramer.incl k)) = (P.eval (g.map (Aster71.Plane.Cramer.incl k))).map (mirror k) := by
  let f := mapRingHom (mirror k)
  have he : f (g.map (Aster71.Plane.Cramer.incl k))=g.map (Aster71.Plane.Cramer.incl k) := by
    change (g.map _).map _=_
    rw [Polynomial.map_map]
    exact congrArg (fun u=>g.map u) (RingHom.ext mirror_incl)
  rw [twist,eval_map]
  exact (congrArg (fun z=>P.eval₂ f z) he.symm).trans (eval₂_at_apply _ _)

end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

theorem sample_price {S J:Finset κ} (hs:Set.InjOn site ↑I)
    (ha:S⊆I) (hb:J⊆I) (hg:g≠0)
    (hl:∀i∈J,(«X»-C (site i))^(μ i)∣g)
    (hm:∀i∈S,(«X»-C (site i))∣g) :
    (∑i∈J,μ i)+(S\J).card ≤ g.natDegree := by
  let w (i:κ) := if i∈J then μ i else 1
  have hu : J ∪ (S\J) ⊆ I := union_subset hb (Subset.trans sdiff_subset ha)
  have hh : (∑i∈J ∪ (S\J), w i)  ≤  g.natDegree := by
    refine sum_order (hs.mono hu) hg ?_
    intro i hi
    rcases mem_union.mp hi with h|h
    · rw [show w i=μ i by simp [w,h]]
      exact hl _ h
    obtain ⟨hi',hni⟩ := mem_sdiff.mp h
    rw [show w i=1 by simp [w,hni],pow_one]
    exact hm _ hi'
  have he : ∑i∈J,w i = ∑i∈J,μ i := sum_congr rfl (fun i hi=>if_pos hi)
  have hq : ∑i∈S\J,w i = ∑_∈S\J,1 := sum_congr rfl (fun i hi=>if_neg (mem_sdiff.mp hi).2)
  rw [sum_union disjoint_sdiff_self_right,he,hq] at hh
  simpa using hh

theorem subset_count {S J:Finset κ} {p:κ→Prop} [DecidablePred p] (h:J⊆I)
    (hp:S=I.filter p) : (S\J).card+(J.filter p).card=S.card := by
  subst S
  have h1 : (I.filter p)\J = (I.filter p).filter fun i=>i∉J := by ext i; simp
  have h2 : J.filter p=(I.filter p).filter fun i=>i∈J := by
    ext i
    simp only [mem_filter]
    exact ⟨fun ⟨hc,hd⟩=>⟨⟨h hc,hd⟩,hc⟩,fun ⟨⟨_,hd⟩,hc⟩=>⟨hc,hd⟩⟩
  rw [h1,h2,add_comm,card_filter_add_card_filter_not]

theorem aligned_price {J:Finset κ}
    (hs:Set.InjOn site ↑I) (hj:J⊆I)
    (p:κ→Prop) [DecidablePred p] (t:κ→Prop) [DecidablePred t] (hg:g≠0)
    (hl:∀i∈J,(«X»-C (site i))^(μ i)∣g)
    (hm:∀i∈I,p i → ¬t i → («X»-C (site i))∣g)
    (hh:49*(I.filter fun i=>p i ∧ t i).card ≤ 50*(J.filter fun i=>p i ∧ t i).card) :
    50*(∑i∈J,μ i)+49*(I.filter p).card ≤ 50*(g.natDegree+(J.filter p).card) := by
  have ha := sample_price (S:=I.filter fun i=>p i ∧ ¬t i) hs (filter_subset ..) hj hg hl
    (fun i hi=>hm i (mem_filter.mp hi).1 (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2)
  have hp := subset_count (p:=fun i=>p i∧¬t i) hj rfl
  have split (S:Finset κ) : (S.filter fun i=>p i ∧ t i).card+
      (S.filter fun i=>p i ∧ ¬t i).card = (S.filter p).card := by
    simpa only [filter_filter] using (card_filter_add_card_filter_not (s:=S.filter p) t)
  have := split I
  have := split J
  omega

end Aster71.Plane.Cramer.Pentagon
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

theorem separate_price {R J:Finset κ}
    (hs:Set.InjOn site ↑I) (hr:R⊆I) (t:κ→Prop) [DecidablePred t] (hg:g≠0)
    (hm:∀i∈R, ¬t i → g.eval (site i)=0)
    (hh:49*(I.filter fun i=>i∈R ∧ t i).card  ≤  50*(J.filter fun i=>i∈R ∧ t i).card) :
    49*R.card ≤ 49*g.natDegree+50*(J.filter fun i=>i∈R).card := by
  have hz := sum_order (I:=R.filter fun i=>¬t i) (μ:=fun _=>1)
    (hs.mono (Subset.trans (filter_subset ..) hr)) hg (fun i hi=>by
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (hm i (mem_filter.mp hi).1 (mem_filter.mp hi).2))
  simp at hz
  have h1 : R.filter t = I.filter fun i=>i∈R ∧ t i := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h=>⟨hr h.1,h⟩,And.right⟩
  have h2 : J.filter (fun i=>i∈R ∧ t i) ⊆ J.filter (fun i=>i∈R) :=
    fun i hi=>mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  rw [←h1] at hh
  have := card_le_card h2
  have := card_filter_add_card_filter_not (s:=R) t
  omega

theorem summed {J:Finset κ} (hs:Set.InjOn site ↑I) (hj:J⊆I) (hg:g≠0)
    (p:κ→Prop) [DecidablePred p] (t:κ→Prop) [DecidablePred t]
    (he:∀i∈I,(«X»-C (site i))^((if p i then 1 else 0)+
      (if i∈J ∧ t i then 1 else 0)) ∣g) :
    (I.filter p).card + (J.filter t).card  ≤  g.natDegree := by
  have hh := sum_order hs hg he
  rw [sum_add_distrib,←card_filter,←card_filter] at hh
  have ht : (I.filter fun i=>i∈J ∧ t i)=J.filter t := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨hj h.1,h⟩⟩
  rwa [ht] at hh

theorem high_price (hs:Set.InjOn site ↑I) (hg:g≠0)
    (he:∀i∈I,4 ≤ μ i → «X»-C (site i)∣g) : (I.filter fun i=>4 ≤ μ i).card ≤ g.natDegree := by
  have hh := sum_order (I:=I.filter fun i=>4 ≤ μ i) (μ:=fun _=>1)
    (hs.mono (filter_subset ..)) hg (fun i hi=>by
      rw [pow_one]
      exact he i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  simpa using hh

end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
section
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
theorem select (hl:45000000000000000 ≤ Γ.card)
    (hi:Set.InjOn «Y» ↑Γ) (I:Finset κ) (J:ι→Finset κ)
    (p:κ→Prop) [DecidablePred p] (t:κ→Prop) [DecidablePred t]
    (h4:∀i∈I,p i → t i → (Γ.filter fun z=>i∉J z).card ≤ 2*(2*194310)^2*450)
    (h5:∀i∈I,μ i=5 → (Γ.filter fun z=>i∉J z).card ≤ 2*(2*194310)^2*19)
    (hp:P≠0) (hd:P.natDegree ≤ 5) (hq:Q.natDegree=3) (hc:(3:K)≠0) :
    ∃Δ⊆Γ, 2*(2*194310)^2*120000<Δ.card ∧
      (∀z∈Δ,49*(I.filter fun i=>p i ∧ t i).card  ≤  50*((J z).filter fun i=>p i ∧ t i).card) ∧
      (∀z∈Δ,319*(I.filter fun i=>μ i=5).card  ≤ 320*((J z).filter fun i=>μ i=5).card) ∧
      (∀z∈Δ,P.eval («Y» z)≠0) ∧ (∀z∈Δ,eye Q («Y» z)≠0) := by
  obtain ⟨A,hA,hA',ha⟩ := trim_mark (f:=50) (M:=2*(2*194310)^2*450) I Γ J
    (fun i=>p i ∧ t i) (fun i hi h=>h4 i hi h.1 h.2)
  obtain ⟨B,hB,hB',hb⟩ := trim_mark (f:=320) (M:=2*(2*194310)^2*19) I A J
    (fun i=>μ i=5) (fun i hi h=> (card_le_card (filter_subset_filter _ hA)).trans (h5 i hi h))
  have hB₀ := Subset.trans hB hA
  obtain ⟨C,hC,hC',h₁⟩ := trim_roots (hi.mono (show (↑B:Set ι)⊆↑Γ from hB₀)) hp
  have hC₀ := Subset.trans hC hB₀
  obtain ⟨D,hD,hD',h₂⟩ := eye_trim hq hc (hi.mono (show (↑C:Set ι)⊆↑Γ from hC₀))
  refine ⟨D,Subset.trans hD hC₀,by omega,fun z hz=>ha z (hB (hC (hD hz))),
    fun z hz=>hb z (hC (hD hz)),fun z hz=>h₁ z (hD hz),h₂⟩

theorem sum_fees (hs:Set.InjOn site ↑I) (hg:g≠0) (hdeg:g.natDegree ≤ H)
    (h:∀i∈I,(«X»-C (site i))^(μ i) ∣ g) :
    (∑i∈I,μ i) ≤ H := (sum_order hs hg h).trans hdeg

end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

namespace Pent
open Koala29.Contact.Syl Pentagon
abbrev crop (g:k[X]) := g.map (Aster71.Plane.Cramer.incl k)
abbrev graph (I:Finset α) (site value:α→k) (g:k→k[X]) (z:k) :=
  I.filter fun i=>(g z).eval (site i)=value i

theorem crop_inj (h:Set.InjOn g ↑Γ) : Set.InjOn (fun z=>crop (g z)) ↑Γ := by
  intro z hz w hw he
  apply h hz hw
  exact Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective he

theorem crop_eval (g:k[X]) (ξ:k) : (crop g).eval (Aster71.Plane.Cramer.incl k ξ) = Aster71.Plane.Cramer.incl k (g.eval ξ) := by
  rw [crop,eval_map]
  exact eval₂_at_apply _ _

theorem twist_degree (P:(Frozen k)[X][X]) : (twist P).natDegree=P.natDegree := by
  exact natDegree_map_eq_of_injective (Polynomial.map_injective _ (mirror k).injective) P

theorem twist_weight {P:(Frozen k)[X][X]} {H N:ℕ} (hp:weighted P N H) :
    weighted (twist P) N H := by
  intro j hj
  rw [twist,coeff_map] at hj ⊢
  have hh : P.coeff j≠0 := by intro e;rw [e,map_zero] at hj; contradiction
  exact (Nat.add_le_add_right (natDegree_map_le ..) _).trans (hp j hh)

theorem twist_orders (t:k) {m:ℕ} {f:(Frozen k)[X]}
    (h:(«X»-C (Aster71.Plane.Cramer.incl k t))^m∣f) :
    («X»-C (Aster71.Plane.Cramer.incl k t))^m∣f.map (mirror k) := by
  have he := map_dvd (mapRingHom (mirror k)) h
  change ((«X»-C (Aster71.Plane.Cramer.incl k t))^m).map (mirror k) ∣ f.map (mirror k) at he
  simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,mirror_incl] using he

theorem crop_fixed (g:k[X]) : (crop g).map (mirror k) = crop g := by
  rw [crop,Polynomial.map_map]
  exact congrArg (fun u=>g.map u) (RingHom.ext mirror_incl)

def sample (U P:(Frozen k)[X][X]) (f:k[X]) :=
  U.eval (crop f) - (crop f).derivative * P.eval (crop f)

theorem sample_twist (U P:(Frozen k)[X][X]) (f:k[X]) :
    sample (twist U) (twist P) f=(sample U P f).map (mirror k) := by
  simp only [sample,twist_eval,Polynomial.map_sub,Polynomial.map_mul,
    ←derivative_map,crop_fixed]

theorem hit_defect {P G:(Frozen k)[X][X]} {β γ:(Frozen k)[X]}
    (hr:Ratio P (twist P) β γ G) {U:(Frozen k)[X][X]} (g:k[X]) (ξ:k) {m:ℕ}
    (h:(«X»-C (Aster71.Plane.Cramer.incl k ξ))^m ∣ sample U P g) :
    («X»-C (Aster71.Plane.Cramer.incl k ξ))^m∣(Aster71.Plane.Cramer.Pentagon.defect U (twist U) β γ).eval (crop g) := by
  apply defect_hit hr _ h
  rw [←sample,sample_twist]
  exact twist_orders ξ h

theorem sample_live {P G:(Frozen k)[X][X]} {β γ:(Frozen k)[X]}
    (hr:Ratio P (twist P) β γ G) {U:(Frozen k)[X][X]} (g:k[X])
    (h:(Aster71.Plane.Cramer.Pentagon.defect U (twist U) β γ).eval (crop g)≠0) : sample U P g≠0 := by
  intro hz
  have hz' : sample (twist U) (twist P) g=0 := by rw [sample_twist,hz,Polynomial.map_zero]
  rw [sample,sub_eq_zero] at hz hz'
  apply h
  rw [Aster71.Plane.Cramer.Pentagon.defect,eval_sub,eval_mul,eval_mul,eval_C,eval_C,hz,hz',hr.hq,hr.hp,eval_mul,eval_mul,eval_C,eval_C]
  ring
end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

namespace Pent
open Koala29.Contact.Syl Pentagon
variable {μ:α→ℕ} {H:ℕ} {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]}

structure Case (Γ:Finset k) (g:k→k[X]) (S T:k→k) (I:Finset α) (site value:α→k)
    (A B:Form k) (μ:α→ℕ) (H:ℕ) (β γ:(Frozen k)[X]) (G:(Frozen k)[X][X]) : Prop where
  firm : Firm Γ g S T I site value A B
  num : degreeOf 1 A=5
  den : degreeOf 1 B=3
  contact : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)
  left : weighted (polar k A) 132162 H
  right : weighted (polar k B) 132162 (H-132162)
  low : 5*132162 ≤ H
  ratio : Ratio (polar k B) (twist (polar k B)) β γ G
  budget : ∀Δ⊆Γ, 2*(2*194310)^2*120000<Δ.card →
    Lens.Budget I Δ (graph I site value g) μ 5 H 120000

variable (s:Case Γ g S T I site value A B μ H β γ G)

abbrev E (A:Form k) (β γ:(Frozen k)[X]) := Aster71.Plane.Cramer.Pentagon.defect (polar k A) (twist (polar k A)) β γ

abbrev check (A B:Form k) (site value:α→k) (i:α) := Test A B (site i) (value i)

include s
theorem Case.inj : Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) ↑I :=
  fun _ hx _ hy he => s.firm.sites hx hy ((Aster71.Plane.Cramer.incl k).injective he)

theorem Case.degree : (E A β γ).natDegree ≤ 5 := by
  have hu : (polar k A).natDegree=5 := (polar_natDegree A).trans s.num
  exact defect_deg _ _ hu.le ((twist_degree _).trans hu).le

theorem Case.main : (polar k A).coeff 5≠0 := by
  have hd : (polar k A).natDegree=5 := (polar_natDegree A).trans s.num
  rw [←hd,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hd;omega)

theorem Case.high : 4*132162+β.natDegree+(I.filter fun i=>4 ≤ μ i).card ≤ H := by
  have ht := s.ratio.coeff_le s.right (by have:=s.low;omega) 3 s.ratio.third
  have hh := high_price s.inj s.ratio.third (μ:=μ) (fun i hi hm=>pay_three s.ratio (s.contact i hi) hm)
  omega

theorem Case.pay (z:k) {i:α} (hi:i∈graph I site value g z) :
    («X»-C (Aster71.Plane.Cramer.incl k (site i)))^(μ i) ∣ sample (polar k A) (polar k B) (g z) := by
  obtain ⟨hx,he⟩ := mem_filter.mp hi
  have hh := center_contact_pow (s.contact i hx)
  exact mark ((crop_eval ..).trans (congrArg (Aster71.Plane.Cramer.incl k) he)) hh.2.1 hh.2.2

theorem Case.payment (z:k) (hz:z∈Γ)
    (hne:(E A β γ).eval (crop (g z))≠0) :
    (∑i∈graph I site value g z,μ i) ≤ H := by
  have hd : (crop (g z)).natDegree ≤ 132162 := (natDegree_map_le ..).trans (s.firm.degrees z hz)
  exact sum_fees (s.inj.mono (filter_subset ..)) (sample_live s.ratio (g z) hne)
    (derivative_eval s.right s.left (by have:=s.low;omega) hd)
    (fun i hi=>s.pay z hi)

theorem Case.eye_payment (z:k) (hz:z∈Γ) (hne:eye G (crop (g z))≠0)
    (R:Finset α) (hr:∀i∈I, μ i=4 → i∉R → Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift (site i) (value i) A) 0 3=0) :
    3*132162+β.natDegree+(I.filter fun i=>4 ≤ μ i).card +
      ((graph I site value g z).filter fun i=>3 ≤ μ i ∧ i∉R).card ≤ H := by
  have hd : (crop (g z)).natDegree ≤ 132162 := (natDegree_map_le ..).trans (s.firm.degrees z hz)
  have hu := s.ratio.eye_le s.right (by have:=s.low;omega) hd
  have he := summed (J:=graph I site value g z) s.inj (filter_subset ..) hne (fun i=>4 ≤ μ i)
    (fun i=>3 ≤ μ i ∧ i∉R) (fun i hi=>pay_eye s.ratio (s.contact i hi) _ _
       (fun ht=>(crop_eval ..).trans (congrArg (Aster71.Plane.Cramer.incl k) (mem_filter.mp ht.1).2))
       (fun ht=>ht.2.1) (fun ht e=>hr i hi e ht.2.2))
  omega

end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

namespace Pent
open Koala29.Contact.Syl Pentagon
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {H:ℕ} {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]}
variable (s:Case Γ g S T I site value A B μ H β γ G)
include s

theorem Case.choose (p:α→Prop) [DecidablePred p] (hp:∀i∈I,p i → μ i=4) :
    let J:=graph I site value g
    let t:=check A B site value
    ∃Δ⊆Γ,Lens.Budget I Δ J μ 5 H 120000 ∧
      (∀z∈Δ,49*(I.filter fun i=>p i ∧ t i).card ≤ 50*((J z).filter fun i=>p i ∧ t i).card) ∧
      (∀z∈Δ,319*(I.filter fun i=>μ i=5).card ≤ 320*((J z).filter fun i=>μ i=5).card) ∧
      (∀z∈Δ,(E A β γ).eval (crop (g z))≠0) ∧ (∀z∈Δ,eye G (crop (g z))≠0) := by
  have hd := s.firm.disparity (by rw [s.num];decide) (by rw [s.den];decide)
  have he := s.ratio.defect_ne hd
  have hc : (3:k)≠0 := by
    simpa using (mt (CharP.cast_eq_zero_iff k 2130706433 3).mp Dp)
  have hc' : (3:Frozen k)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (Aster71.Plane.Cramer.incl k).injective).mpr hc
  have eq (i:α) (hi:i∈I) :
      (Γ.filter fun z=>i∉graph I site value g z) =
      (Γ.filter fun z=>(g z).eval (site i)≠value i) := by
    ext z
    simp [graph,hi]
  have h4 (i:α) (hi:i∈I) (hy:p i) (ht:check A B site value i) :
      (Γ.filter fun z=>i∉graph I site value g z).card ≤ 2*(2*194310)^2*450 := by
    rw [eq i hi]
    have hh := s.contact i hi
    rw [hp i hi hy] at hh
    exact s.firm.miss_four s.num.le s.den.le hh ht
  have h5 (i:α) (hi:i∈I) (hy:μ i=5) :
      (Γ.filter fun z=>i∉graph I site value g z).card ≤ 2*(2*194310)^2*19 := by
    rw [eq i hi]
    have hh := s.contact i hi
    rw [hy] at hh
    exact s.firm.miss_five s.num.le s.den.le hh
  obtain ⟨Δ,hΔ,hcap,hrest⟩ := Pentagon.select s.firm.large (crop_inj s.firm.inj)
    I (graph I site value g) p (check A B site value) h4 h5 he s.degree s.ratio.deg hc'
  exact ⟨Δ,hΔ,s.budget Δ hΔ hcap,hrest⟩

theorem Case.obstruct {i:α} (hi:i∈I) (hy:μ i=4) (ho:¬check A B site value i) :
    (Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift (site i) (value i) A) 0 3≠0 →
      ((E A β γ).coeff 5).eval (Aster71.Plane.Cramer.incl k (site i))=0) ∧
    (((E A β γ).coeff 5).eval (Aster71.Plane.Cramer.incl k (site i))=0 →
      ∀g:(Frozen k)[X],«X»-C (Aster71.Plane.Cramer.incl k (site i)) ∣ (E A β γ).eval g) := by
  have hh := s.contact i hi
  rw [hy] at hh
  exact obstruction s.firm s.num.le s.den.le s.ratio hh ho

end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

namespace Pent
open Koala29.Contact.Syl Pentagon
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {H:ℕ} {β γ:(Frozen k)[X]} {G:(Frozen k)[X][X]}
variable (s:Case Γ g S T I site value A B μ H β γ G)
private theorem combine {r d b c n : ℕ} (hu:49*r ≤ 49*d+50*c) (hd:n+d ≤ b) :
    49*(r+n) ≤ 49*b+50*c := by omega

include s

theorem Case.eliminate : False := by
  by_cases h5 : (E A β γ).coeff 5=0
  · obtain ⟨Δ,hΔ,q,hh,hn,he,_⟩ := s.choose (fun i=>μ i=4) (fun _ _ e=>e)
    apply q.parallel s.high (s.ratio.aligned s.left s.main h5) _ hn
    intro z hz
    have hg := he z hz
    have hd : (crop (g z)).natDegree ≤ 132162 := (natDegree_map_le ..).trans (s.firm.degrees z (hΔ hz))
    have hv := s.ratio.defect_eval s.left (twist_weight s.left) hd
    have hu := aligned_price s.inj (q.sub z hz) (fun i=>μ i=4) (check A B site value) hg
      (fun i hi=>hit_defect s.ratio _ _ (s.pay z hi))
      (fun i hi hy ho=>(s.obstruct hi hy ho).2 (by rw [h5,eval_zero]) _)
      (hh z hz)
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hv _))
  let R:=I.filter fun i=>μ i=4 ∧ Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift (site i) (value i) A) 0 3≠0
  have hr : R⊆I.filter fun i=>μ i=4 :=
    fun i hi=>mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  obtain ⟨Δ,hΔ,q,hh,hn,he,hg⟩ := s.choose (fun i=>i∈R)
    (fun _ _ hi=>(mem_filter.mp hi).2.1)
  refine q.independent R hr s.high (fun z hz=>s.payment z (hΔ hz) (he z hz))
    (fun z hz=>s.eye_payment z (hΔ hz) (hg z hz) R ?_) ?_ hn
  · intro i hi hy ho
    by_contra ha
    exact ho (mem_filter.mpr ⟨hi,hy,ha⟩)
  intro z hz
  have hd := s.ratio.distinct s.left (twist_weight s.left) s.low
  have hu := separate_price s.inj (show R⊆I from filter_subset ..) (check A B site value) h5
    (fun i hi ht=>(s.obstruct (mem_filter.mp hi).1 (mem_filter.mp hi).2.1 ht).1
      (mem_filter.mp hi).2.2)
    (hh z hz)
  unfold E at hu
  exact combine hu hd

end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

open Koala29.Contact.Syl Pentagon
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {H:ℕ}

theorem Firm.pent_row (h:Firm Γ g S T I site value A B)
    (ha:degreeOf 1 A=5) (hb:degreeOf 1 B=3)
    (hμ:∀i∈I, mc («X»-C (site i))^(μ i)∣tube (site i) (value i) (law A B))
    (ha':weighted (polar k A) 132162 H)
    (hb':weighted (polar k B) 132162 (H-132162))
    (hl:5*132162 ≤ H)
    (hbud:∀Δ⊆Γ, 2*(2*194310)^2*120000<Δ.card → Lens.Budget I Δ (Pent.graph I site value g) μ 5 H 120000) :
    let P:=polar k B
    let Q:=Pent.twist P
    C (P.coeff 3)*Q≠C (Q.coeff 3)*P := by
  intro P Q hc
  have hp : P.natDegree=3 := (polar_natDegree B).trans hb
  have hq : Q.natDegree=3 := (Pent.twist_degree P).trans hp
  have hh : (P.coeff 3).natDegree=(Q.coeff 3).natDegree := by
    rw [show Q=Pent.twist P from rfl,Pent.twist,coeff_map]
    change _ = ((P.coeff 3).map (Pent.mirror k)).natDegree
    exact (natDegree_map_eq_of_injective (Pent.mirror k).injective _).symm
  obtain ⟨β,γ,G,hr⟩ := ratio_exists hp hq hh hc
  let s:Pent.Case Γ g S T I site value A B μ H β γ G:= ⟨h,ha,hb,hμ,ha',hb',hl,hr,hbud⟩
  exact s.eliminate


end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}

open Koala29.Contact.Syl Pentagon
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {δ cap:ℕ}

theorem Firm.pent_budget (h:Firm Γ g S T I site value A B)
    (hδ:δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hr:∀i∈I, μ i ≤ δ)
    (Δ:Finset k) (hΔ:Δ⊆Γ) (hc:2*(2*194310)^2*cap<Δ.card)
    (hw:∀(D b L a:ℕ) (n:α→ℕ), δ ≤ D → 1 ≤ b → 1 ≤ L → 2*b ≤ D → 2*(b-1) ≤ D-δ →
      2*(2*194310)^2*(D+D+3*b*δ+2*δ*L)<Δ.card → (∀ i∈I, μ i ≤ n i) →
      (∀ z∈Δ, a ≤ ∑i∈Pent.graph I site value g z,n i) →
      Lens.Window I μ n (altitude 132162 (law A B)) δ D b L a) :
    Lens.Budget I Δ (Pent.graph I site value g) μ δ (altitude 132162 (law A B)) cap := by
  refine ⟨h.size, fun z hz=>h.hits z (hΔ hz), fun z _=>filter_subset ..,hδ ▸ law_altitude A h.live 132162,hr,?_⟩
  intro D b L a n hd hb hl ho hi hcap hn hv
  exact hw D b L a n hd hb hl ho hi (lt_of_le_of_lt (Nat.mul_le_mul_left _ hcap) hc) hn hv

theorem Firm.pent_large (h:Firm Γ g S T I site value A B) (hΔ:Γ.card ≤ Δ.card+15) :
    2*(2*194310)^2*148980<Δ.card := by
  have := h.large
  omega

namespace Pent
structure High (Γ:Finset k) (g:k→k[X]) (S T:k→k) (I:Finset α) (site value:α→k)
    (A B:Form k) (μ:α→ℕ) (H:ℕ) : Prop where
  firm : Firm Γ g S T I site value A B
  num : degreeOf 1 A=5
  den : degreeOf 1 B=3
  contact : ∀i∈I,mc («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)
  left : weighted (polar k A) 132162 H
  right : weighted (polar k B) 132162 (H-132162)
  low : 5*132162 ≤ H
  cross : C ((polar k B).coeff 3)*twist (polar k B)≠C ((twist (polar k B)).coeff 3)*polar k B
  budget : ∀ Δ⊆Γ, Γ.card ≤ Δ.card+15 → Lens.Budget I Δ (graph I site value g) μ 5 H 148980
end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}


private def cols (m:ℕ) (i:Fin 3) : ℕ :=
  if m=5 then 2-i.val else if 3 ≤ m then 1-i.val else 0

private def rows (m:ℕ) (i:Fin 6) : ℕ :=
  if m=5 then 6-i.val else if m=4 then max 1 (4-i.val)
  else if m=3 then ![3,2,1,1,0,0] i else if i.val<m then 1 else 0

private theorem bank :
    ∀m:Fin 6, Lens.priceRB m.val + (∑ i,cols m.val i)+(∑i,cols m.val i)  ≤  ∑i,rows m.val i := by
  decide +kernel

private theorem deal :
    ∀m:Fin 6,∀i:Fin 6,∀j:Fin 3,j.val ≤ i.val →
    i.val-j.val ≤ 3 → rows m.val i-cols m.val j  ≤  first_fee (i.val-j.val) m.val := by
  decide +kernel

private def debt (m:ℕ) (j:Fin (3+3)) : ℕ := j.addCases (cols m) (cols m)

private theorem drawer (hm:m ≤ 5)
    (hp:∀j,(«X»-C α)^(first_fee j m) ∣ P.coeff j)
    (hq:∀j,(«X»-C α)^(first_fee j m) ∣ Q.coeff j)
    (i j:Fin (3+3)) :
    («X»-C α)^(rows m i-debt m j) ∣ sylvester P Q 3 3 i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,debt,Fin.addCases_left]
    split
    · rename_i h
      exact dvd_trans (pow_dvd_pow _ (deal ⟨m,by omega⟩ i j h.1 (by have := h.2;omega))) (hq _)
    exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,debt,Fin.addCases_right]
    split
    · rename_i h
      exact dvd_trans (pow_dvd_pow _ (deal ⟨m,by omega⟩ i j h.1 (by have := h.2;omega))) (hp _)
    exact dvd_zero _

theorem syllable (hm:m ≤ 5)
    (hp:∀j,(«X»-C α)^(first_fee j m) ∣ P.coeff j)
    (hq:∀j,(«X»-C α)^(first_fee j m) ∣ Q.coeff j) :
    («X»-C α)^(Lens.priceRB m) ∣ resultant P Q 3 3 := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (3+3)) := rows m (σ i)-debt m i
  have hi : Lens.priceRB m + (∑i:Fin (3+3),debt m i)  ≤  ∑i:Fin (3+3),rows m i := by
    rw [Fin.sum_univ_add]
    simp only [debt,Fin.addCases_left,Fin.addCases_right,←Nat.add_assoc]
    exact bank ⟨m,by omega⟩
  have ho : (∑i:Fin (3+3),rows m i)  ≤  (∑i,a i) + ∑i,debt m i := by
    rw [← Equiv.sum_comp σ,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp only [a]
    omega 
  refine dvd_trans (pow_dvd_pow _ (Nat.le_of_add_le_add_right (hi.trans ho))) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => drawer hm hp hq (σ i) i)


end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
section
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}


open Directions
variable {Γ : Finset ι} {J:ι→Finset κ}

theorem twin_factor (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (ht:resultant P Q 3 3=0) :
    ∃ G:K[X][X], Irreducible G ∧ 0<G.natDegree ∧ G ∣ P ∧ G ∣ Q := by
  have hn : P≠0 := by intro h;rw [h,natDegree_zero] at hp;omega
  have hm : P.primPart≠0 := ne_zero_of_dvd_ne_zero hn (primPart_dvd P)
  have hp' : P.primPart.natDegree=3 := by rwa [natDegree_primPart]
  have hr : ¬ IsRelPrime P.primPart Q := by
    intro hh
    have ht' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.primPart.natDegree) hq.le hh
    rw [hp'] at ht'
    have hc : P.content ≠ 0 := mt content_eq_zero_iff.mp hn
    rw [eq_C_content_mul_primPart P,resultant_C_mul_left] at ht
    exact mul_ne_zero (pow_ne_zero _ hc) ht' ht
  unfold IsRelPrime at hr
  push Not at hr
  obtain ⟨W,hpW,hqW,hu⟩ := hr
  obtain ⟨G,hG,hGW⟩ := WfDvdMonoid.exists_irreducible_factor hu (ne_zero_of_dvd_ne_zero hm hpW)
  have hGP := hGW.trans hpW
  refine ⟨G,hG,?_,hGP.trans (primPart_dvd P),hGW.trans hqW⟩
  by_contra! hh
  have hx := eq_C_of_natDegree_eq_zero (show G.natDegree=0 by omega)
  rw [hx] at hGP
  exact hG.not_isUnit (hx.symm ▸ isUnit_C.mpr (isPrimitive_primPart P _ hGP))

theorem twin (p:Beam I site val μ H P) (q:Beam I site val μ H Q)
    (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (wp:weighted P 132162 (H-132162)) (wq:weighted Q 132162 (H-132162))
    (hin:Set.InjOn site ↑I) (w:Lens.Budget I Γ J μ 5 H 148980) :
    ∃ G:K[X][X], Irreducible G ∧ 0<G.natDegree ∧ G ∣ P ∧ G ∣ Q := by
  apply twin_factor hp hq
  by_contra he
  have hs : (∑i∈I,Lens.priceRB (μ i))  ≤  (resultant P Q 3 3).natDegree := by
    refine sum_fees hin he le_rfl ?_
    intro i hi
    have hr := resultant_shift (R:=P) hq.le (C (val i))
    rw [hp] at hr
    rw [←hr]
    exact syllable (w.max i hi) (p.loc i hi) (q.loc i hi)
  have hl := w.low
  have hc : H-132162=3*132162+(H-4*132162) := by omega
  rw [hc] at wp wq
  have hd := degree_resultant wp wq
  apply w.rb
  omega


end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
structure Slice (I:Finset κ) (site val:κ→K) (μ:κ→ℕ) (H:ℕ) (P Q U:K[X][X])
    (Γ:Finset ι) (J:ι→Finset κ) («Y»:ι→K[X]) : Prop where
  p : Beam I site val μ H P
  q : Beam I site val μ H Q
  dp : P.natDegree=3
  dq : Q.natDegree=3
  wp : weighted P 132162 (H-132162)
  wq : weighted Q 132162 (H-132162)
  wu : weighted U 132162 H
  du : U.natDegree=5
  rel : IsRelPrime U P
  localU : ∀i∈I, 0<μ i → Koala29.Contact.Syl.ordinary
    (C «X»*moved (site i) (val i) U-«X»*moved (site i) (val i) P) (μ i-1+2)
  diff : C (P.coeff 3)*Q≠C (Q.coeff 3)*P
  hs : Set.InjOn site ↑I
  hy : Set.InjOn «Y» ↑Γ
  degree : ∀ z∈Γ,(«Y» z).natDegree ≤ 132162
  hit : ∀ z∈Γ,∀i∈J z,(«Y» z).eval (site i)=val i
  pay : ∀ z∈Γ,(∑i∈J z,μ i) ≤ H
  bounds : ∀Δ⊆Γ,Γ.card ≤ Δ.card+4 → Lens.Budget I Δ J μ 5 H 148980
  hc : ∀m:ℕ,0<m → m ≤ 3 → (m:K)≠0

def gap (P Q:K[X][X]) := C (P.coeff 3)*Q-C (Q.coeff 3)*P

theorem coeff_gap (P Q:K[X][X]) (j:ℕ) :
    (gap P Q).coeff j=crossAt P Q 3 j := by
  rw [gap,coeff_sub,coeff_C_mul,coeff_C_mul,crossAt]

variable (s:Slice I site val μ H P Q U Γ J «Y»)
include s

theorem Slice.full : Lens.Budget I Γ J μ 5 H 148980 := s.bounds Γ (Subset.refl _) (by omega)
theorem Slice.ne : gap P Q≠0 := sub_ne_zero.mpr s.diff
theorem Slice.le : (gap P Q).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_gap,crossAt]
  by_cases hj':j=3
  · rw [hj',mul_comm,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (p:=Q) (by have:=s.dq;omega : Q.natDegree<j),
      coeff_eq_zero_of_natDegree_lt (p:=P) (by have:=s.dp;omega : P.natDegree<j)]
  ring

theorem Slice.unit :
    ∃ G:K[X][X], Irreducible G ∧ 0<G.natDegree ∧ G ∣ P ∧ G ∣ Q ∧ G ∣ gap P Q := by
  obtain ⟨G,hG,hd,hp,hq⟩ := twin s.p s.q s.dp s.dq s.wp s.wq s.hs s.full
  exact ⟨G,hG,hd,hp,hq,dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)⟩

theorem Slice.gap_pos : 0<(gap P Q).natDegree := by
  obtain ⟨G,_,hd,_,_,hg⟩ := s.unit
  exact hd.trans_le (natDegree_le_of_dvd hg s.ne)

end Aster71.Plane.Cramer.Pentagon
end
end
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}


namespace Pent
open Koala29.Contact.Syl Pentagon Directions
variable [Infinite k] [CharP k 2130706433] {μ:α→ℕ} {H:ℕ}
variable (s:High Γ g S T I site value A B μ H)

theorem sample_ne {P U:(Frozen k)[X][X]} (g:k[X])
    (he:(U*twist P-twist U*P).eval (crop g)≠0) :
    sample U P g≠0 := by
  intro hh
  have ht : sample (twist U) (twist P) g=0 := by rw [sample_twist,hh,Polynomial.map_zero]
  rw [sample] at hh ht
  apply he
  rw [eval_sub,eval_mul,eval_mul,sub_eq_zero.mp hh,sub_eq_zero.mp ht]
  ring

include s

theorem High.slice :
    ∃ Δ:Finset k, Slice I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ H
      (polar k B) (twist (polar k B)) (polar k A) Δ (graph I site value g) (fun z=>crop (g z)) := by
  have hp : (polar k B).natDegree=3 := (polar_natDegree B).trans s.den
  have hu : (polar k A).natDegree=5 := (polar_natDegree A).trans s.num
  let D:=polar k A*twist (polar k B)-twist (polar k A)*polar k B
  have hd : D.natDegree ≤ 8 := by
    refine (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_))
    all_goals rw [twist_degree,hp,hu]
  have hn : D≠0 := sub_ne_zero.mpr (s.firm.disparity (by have:=s.num;omega) (by have:=s.den;omega))
  obtain ⟨Δ,hΔ,hΓ,he⟩ := trim_roots (crop_inj s.firm.inj) hn
  have low:=s.low
  have pp:Beam I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ H (polar k B) := by
    refine ⟨hp.le,?_,?_⟩
    · intro j hj
      by_cases hx:(polar k B).coeff j=0
      · rw [hx,natDegree_zero];omega
      have :=s.right j hx
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (Nat.add_le_add_right this 132162).trans (Nat.sub_add_cancel (by omega)).le
    intro i hi j
    have h := center_contact_pow (s.contact i hi)
    exact beam_moved _ _ _ h.2.1 h.2.2 j
  have hs:Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hh => s.firm.sites hx hy ((Aster71.Plane.Cramer.incl k).injective hh)
  have hy:∀z∈Δ,(crop (g z)).natDegree ≤ 132162 :=
    fun z hz=>(natDegree_map_le ..).trans (s.firm.degrees z (hΔ hz))
  have ht:∀z:k,∀i∈graph I site value g z,(crop (g z)).eval (Aster71.Plane.Cramer.incl k (site i))=Aster71.Plane.Cramer.incl k (value i) :=
    fun z _ hi=>(crop_eval ..).trans (congrArg (Aster71.Plane.Cramer.incl k) (mem_filter.mp hi).2)
  refine ⟨Δ,pp,pp.transfer (mirror k) (fun _=>mirror_incl _) (fun _=>mirror_incl _),
    hp,(twist_degree _).trans hp,s.right,twist_weight s.right,s.left,hu,
    polar_prime s.firm.reduced,fun i hi=>(center_contact_pow (s.contact i hi)).2.2,
    s.cross,hs,(crop_inj s.firm.inj).mono (fun _ hi=>hΔ hi),hy,fun z _ =>ht z,?_,?_,?_⟩
  · intro z hz
    refine sum_fees (hs.mono (filter_subset ..)) (sample_ne (g z) (he z hz))
      (derivative_eval s.right s.left (by omega) (hy z hz)) ?_
    intro i hi
    have hh := center_contact_pow (s.contact i (mem_filter.mp hi).1)
    exact mark (ht z i hi) hh.2.1 hh.2.2
  · intro D hD hc
    exact s.budget D (hD.trans hΔ) (by omega)
  intro m hm hm'
  have h : (m:k)≠0 := mt (CharP.cast_eq_zero_iff k 2130706433 m).mp
    (fun hx=>by have:=Nat.le_of_dvd hm hx;omega)
  simpa only [map_natCast] using (map_ne_zero_iff _ (Aster71.Plane.Cramer.incl k).injective).mpr h

end Pent

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
section
section
set_option maxHeartbeats 980000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F P Q : Poly k}
  {w : Rect} {s t : k} {y : Polynomial k}


variable {ι:Type}
def nextAdvance (F Q:Poly k) (n:ℕ) (P:Poly k) :=
  Q * drift P + F * pderiv 1 P - C (n:Polynomial k)*drift Q*P
def nextJet (F Q:Poly k) : ℕ → Poly k
  | 0 => MvPolynomial.X 0
  | n+1 => nextAdvance F Q n (nextJet F Q n)

private theorem at_cycle (y : Polynomial k) (s t : k) (F : Poly k) :
    (track y s t F).derivative=track y s t (drift F) +
      y.derivative.derivative * track y s t (pderiv 1 F) := by
  have hv : track y s t (MvPolynomial.X 1)=y.derivative := by simp [track]
  rw [chain,drift,map_add,map_mul,hv]


private theorem next_step (h : track y s t Q*y.derivative.derivative = track y s t F)
    (hv : degreeOf 1 Q=0) (n:ℕ) (P:Poly k) :
    track y s t (nextAdvance F Q n P) =
      track y s t Q*(track y s t P).derivative -
      (n:Polynomial k)*(track y s t Q).derivative*track y s t P := by
  have hc : track y s t (C (n:Polynomial k)*drift Q)=(n:Polynomial k)*track y s t (drift Q) := by
    simp [track]
  simp only [nextAdvance,map_sub,map_add,map_mul,at_cycle,part_static hv,map_zero,mul_zero,add_zero,←h]
  have hh:track y s t (C (n:Polynomial k))=(n:Polynomial k) := by simp [track]
  rw [hh]
  ring

private theorem along_power_next (n : ℕ) (p q : Polynomial k) :
    p * (p^n*q).derivative - (n:Polynomial k)*p.derivative*(p^n*q) =
      p^(n+1)*q.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_mul,Polynomial.derivative_pow,Nat.succ_sub_one,pow_succ p (n+1),
      pow_succ p n,map_natCast]
    ring

theorem next_at (h : track y s t Q*y.derivative.derivative = track y s t F) (hv : degreeOf 1 Q=0) (j : ℕ) :
    track y s t (nextJet F Q j) = track y s t Q^j * (Polynomial.derivative^[j]) y := by
  induction j with
  | zero => simp [nextJet,track]
  | succ j ih =>
    rw [nextJet,next_step h hv,ih,along_power_next,Function.iterate_succ_apply']


structure Cycle (w:Rect) (F Q:Poly k) : Prop where
  pos : ∀ i, 0<w i
  vel : degreeOf 1 Q=0
  qsize : ∀ i,degreeOf i Q≤2*w i
  fsize : ∀ i,degreeOf i F≤2*w i

theorem Cycle.charge (h:Cycle w F Q) (n:ℕ) (P:Poly k) (i:Fin 4) :
    degreeOf i (nextAdvance F Q n P) ≤ degreeOf i P + 2*w i := by
  have hw:=h.pos i
  have hd:=h.qsize i
  have hh:=drift_size P i
  have hh':=drift_size Q i
  have hz : degreeOf i Q + (if i=1 then 1 else 0) ≤ 2*w i := by
    split
    next hi => subst i;rw [h.vel];omega
    omega
  apply (degreeOf_sub_le ..).trans
  refine max_le ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_
  · apply (degreeOf_mul_le ..).trans
    omega
  · apply (degreeOf_mul_le ..).trans
    have hm:=h.fsize i
    have he:=part_bound P i 1
    omega
  apply (degreeOf_mul_le ..).trans
  have : degreeOf i (C (n:Polynomial k)*drift Q) ≤ degreeOf i (drift Q) := degreeOf_C_mul_le ..
  omega

theorem Cycle.next_size (h : Cycle w F Q) (n : ℕ) (i : Fin 4) :
    degreeOf i (nextJet F Q n) ≤ w i*(2*n)+1 := by
  induction n with
  | zero => rw [nextJet,degreeOf_X];split <;>omega
  | succ n ih =>
    rw [nextJet, Nat.mul_succ 2, Nat.mul_add, Nat.mul_comm _ 2]
    exact (h.charge ..).trans (by omega)

variable [CharP k 2130706433]
theorem Cycle.covers {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k} {ξ : k}
    (h : Cycle w F Q) (he : ∀z∈Γ, track (g z) (S z) (T z) Q*(g z).derivative.derivative=track (g z) (S z) (T z) F)
    (hn : ∀z∈Γ, (track (g z) (S z) (T z) Q).eval ξ ≠ 0) :
    Covers (Generic.Budget.fast (levels k w h.pos)) Γ
      (fun z => point ξ (g z) (S z) (T z)) (fun z => Polynomial.taylor ξ (g z)) := by
  intro n hn'
  let d := atTime ξ Q
  let P (j : ℕ) := C (j.factorial:k)⁻¹*d^(n-j)*atTime ξ (nextJet F Q j)
  refine ⟨d^n,P,?_,?_,?_⟩
  · apply mem_room.mpr
    intro i
    have := h.pos i
    apply (degreeOf_pow_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.qsize i)
    apply (Nat.mul_le_mul_left n hm).trans
    change _ ≤ w i*(2*(n+1))
    rw [show n*(2*w i)=w i*(2*n) by ring]
    gcongr <;>omega
  · intro j hj
    apply mem_room.mpr
    intro i
    apply (degreeOf_mul_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.qsize i)
    have h₁ := (degreeOf_C_mul_le (d^(n-j)) i (j.factorial:k)⁻¹).trans
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hm))
    have h₂ := (time_bound ξ (nextJet F Q j) i).trans (h.next_size j i)
    apply (Nat.add_le_add h₁ h₂).trans
    change _ ≤ w i*(2*(n+1))
    rw [show w i*(2*(n+1))=(n-j)*(2*w i)+w i*(2*j)+2*w i by
      conv_lhs => rw [←Nat.sub_add_cancel hj]
      ring]
    have := h.pos i
    omega
  intro z hz
  refine ⟨?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (by rw [show d = _ from rfl,time_value]; exact hn z hz)
  intro j hj
  have hp : (j.factorial:k)≠0 := by
    have hprime : Nat.Prime 2130706433 :=
      (CharP.char_is_prime_or_zero k 2130706433).resolve_right Dp
    exact fun he => (show j<2130706433 by omega).not_ge
      (hprime.dvd_factorial.mp ((CharP.cast_eq_zero_iff k 2130706433 _).mp he))
  have hh : ((Polynomial.derivative^[j]) (g z)).eval ξ =
      (j.factorial:k)*(Polynomial.taylor ξ (g z)).coeff j := by
    rw [←Polynomial.factorial_smul_hasseDeriv, Polynomial.taylor_coeff]
    simp [nsmul_eq_mul]
  dsimp only [P,d]
  rw [map_mul,map_mul,map_pow,map_pow,show point ξ (g z) (S z) (T z)
    (C (j.factorial:k)⁻¹)=(j.factorial:k)⁻¹ from (point ..).commutes _,time_value,time_value,
    next_at (he z hz) h.vel,Polynomial.eval_mul,Polynomial.eval_pow,hh]
  conv_rhs => rw [←Nat.sub_add_cancel hj,pow_add]
  field_simp
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] [CharP k 2130706433] {F G P Q : Poly k} {a r u : Rect}
  {ι α : Type} {I : Finset α} {Γ : Finset ι} {site value : α → k}
  {g : ι → Polynomial k} {S T : ι → k}

local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

theorem cycle_transfer (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (h : Cycle a P Q) (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G)
    (hF : ∀ i, degreeOf i F≤r i) (hG : ∀ i, degreeOf i G≤u i)
    (he : ∀z∈Γ, track (g z) (S z) (T z) F=0)
    (hv : ∀z∈Γ, track (g z) (S z) (T z) Q*(g z).derivative.derivative = track (g z) (S z) (T z) P)
    (hn : ∀z∈Γ, track (g z) (S z) (T z) Q ≠ 0)
    (he' : ∀z∈Γ, track (g z) (S z) (T z) G=0) :
    Γ.card ≤ 2*(2*194310)^2*mix a r u := by
  let E := FractionRing (Polynomial k)
  let p := algebraMap (Polynomial k) E
  let e := p.comp pc
  have hp : Function.Injective p := IsFractionRing.injective ..
  letI : CharP E 2130706433 := charP_of_injective_ringHom e.injective _
  let ξ := p px
  let y : ι → Polynomial E := fun z => (g z).map e
  let s := e ∘ S
  let t := e ∘ T
  have hev (P : Poly k) (z : ι) : track (y z) (s z) (t z) (changeField e P) =
      (track (g z) (S z) (T z) P).map e := lift_track ..
  have he₁ (z) (hz : z∈Γ) : track (y z) (s z) (t z) (changeField e F) = 0 := by
    rw [hev,he z hz,Polynomial.map_zero]
  have hn₁ (z) (hz : z∈Γ) :
      (track (y z) (s z) (t z) (changeField e Q)).eval ξ ≠ 0 := by
    rw [hev,show ξ=p px from rfl]
    exact (coord_lift p _).symm ▸ ((map_ne_zero_iff p hp).mpr (hn z hz))
  have hv₁ (z) (hz:z∈Γ) : track (y z) (s z) (t z) (changeField e Q)*(y z).derivative.derivative =
      track (y z) (s z) (t z) (changeField e P) := by
    rw [hev,hev,←hv z hz,Polynomial.map_mul]
    simp [y,Polynomial.derivative_map]
  have hlift : Cycle a (changeField e P) (changeField e Q) :=
    ⟨h.pos,Nat.eq_zero_of_le_zero ((lift_width ..).trans h.vel.le),
      fun i => (lift_width ..).trans (h.qsize i),fun i => (lift_width ..).trans (h.fsize i)⟩
  have hchart := lifted_chart p hp hN hA hs hi hd
  have hP (P : Poly k) : atTime ξ (changeField e P)=MvPolynomial.map p P := time_lift p P
  have hne {P : Poly k} (h₀ : P≠0) : atTime ξ (changeField e P)≠0 := by
    rw [hP]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective p hp)).mpr h₀
  have hrel : IsRelPrime (atTime ξ (changeField e F)) (atTime ξ (changeField e G)) := by
    rw [hP,hP]
    exact stable_map hr
  exact project a h.pos r u (hne hf) (hne hg) hrel
    (fun i => (time_bound ..).trans ((lift_width ..).trans (hF i)))
    (fun i => (time_bound ..).trans ((lift_width ..).trans (hG i)))
    hchart.hN hchart.hA hchart.overlap hchart.hs hchart.hz hchart.hd hchart.hi
    (hlift.covers hv₁ hn₁)
    (fun z hz => by rw [time_value,he₁ z hz,Polynomial.eval_zero])
    (fun z hz => by rw [time_value,hev,he' z hz,Polynomial.map_zero,Polynomial.eval_zero])
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
variable {k ι α:Type} [Field k] [CharP k 2130706433] {P Q F G:Poly k}
  {g:ι→Polynomial k} {S T:ι→k} {Γ:Finset ι} {I:Finset α}
  {site value:α→k} {d b l:ℕ}

def Orbit (Γ:Finset ι) (g:ι→Polynomial k) (T:ι→k) (d:ℕ) :=
  ∃P Q:Poly k,Low P d 2 2 ∧ Low Q d 0 2 ∧
    (∀z∈Γ,track (g z) 0 (T z) Q * (g z).derivative.derivative =
      track (g z) 0 (T z) P) ∧ (∀z∈Γ,track (g z) 0 (T z) Q≠0)

theorem Low.y (h:Low F d b l) : degreeOf 0 F≤d :=
  degreeOf_le_iff.mpr fun u hu => (Nat.le_add_right ..).trans (h u hu).1

theorem Low.v (h:Low F d b l) : degreeOf 1 F≤b :=
  degreeOf_le_iff.mpr fun u hu => (h u hu).2.1

theorem Low.t (h:Low F d b l) : degreeOf 3 F≤l :=
  degreeOf_le_iff.mpr fun u hu => (h u hu).2.2.2

theorem Low.final_zero (h:Low F d b 0) (y:Polynomial k) (s t:k) :
    track y s t F=track y s 0 F := by
  conv_lhs => rhs;rw [F.as_sum]
  conv_rhs => rhs;rw [F.as_sum]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht:i 3=0:=Nat.eq_zero_of_le_zero (h i hi).2.2.2
  simp [track,eval_monomial,Fin.prod_univ_four,ht]

theorem Orbit.create (hh:limited d 2 l G) (hl:l≤2) (hw:degreeOf 2 G=1)
    (hz:∀z∈Γ,see g T G z=0) (hv:∀z∈Γ,see g T (pderiv 2 G) z≠0)
    (ht:T=S ∨ l=0) : Orbit Γ g S d := by
  obtain ⟨P,Q,hG,hP,hQ,hn⟩:=linear_parts hh hw
  have h₀:pderiv 2 G=Q := by
    rw [hG,map_add,pderiv_mul,hP.deriv,hQ.deriv,pderiv_X_self]
    ring
  have hval {F:Poly k} {b:ℕ} (hp:Low F d b l) (z:ι) :
      see g T F z=track (g z) 0 (S z) F := by
    rw [see,hp.equal _ _ 0]
    rcases ht with rfl|rfl
    · rfl
    rw [hp.final_zero,hp.final_zero _ _ (S z)]
  refine ⟨-P,Q,hP.neg.more le_rfl le_rfl hl,hQ.more le_rfl le_rfl hl,?_,?_⟩
  · intro z h
    specialize hz z h
    rw [hG,see,map_add,map_mul,eval_X,Matrix.cons_val_two] at hz
    rw [map_neg,←hval hP,←hval hQ]
    exact eq_neg_of_add_eq_zero_right hz
  intro z h
  specialize hv z h
  rw [h₀,hval hQ] at hv
  exact hv

theorem Orbit.cycle (hp:Low P d 2 2) (hq:Low Q d 0 2) :
    Cycle (Aster71.Plane.Cubic.Grid.Arc.four (d/2+1) 1 1) P Q := by
  refine ⟨?_,Nat.eq_zero_of_le_zero hq.v,?_,?_⟩
  · intro i;fin_cases i <;> simp [Aster71.Plane.Cubic.Grid.Arc.four]
  · intro i
    fin_cases i
    · exact hq.y.trans (by simp [Aster71.Plane.Cubic.Grid.Arc.four];omega)
    · exact hq.v.trans (by omega)
    · exact hq.free.le.trans (by omega)
    · exact hq.t
  intro i
  fin_cases i
  · exact hp.y.trans (by simp [Aster71.Plane.Cubic.Grid.Arc.four];omega)
  · exact hp.v
  · exact hp.free.le.trans (by omega)
  · exact hp.t

theorem Projected.live_slope {h:ℕ} (p:Projected Γ g S T F P Q G h b)
    (he:∀z∈Γ,track (g z) (S z) (T z) F=0)
    (hv:∀z∈Γ,track (g z) (S z) (T z) (pderiv 1 F) ≠0) :
    ∀z∈Exposed Γ g S T Q,see g T (pderiv 2 G) z≠0 := by
  obtain ⟨M,hm⟩:=p.factor
  intro z hz
  have h₁:=p.runs z hz
  obtain ⟨h',h''⟩:=mem_filter.mp hz
  have h₂:=motion_live p.left p.right p.split (he z h') h'' (hv z h')
  change see g T (pderiv 2 (motion P Q)) z≠0 at h₂
  unfold see at *
  rw [hm,pderiv_mul,map_add,map_mul,map_mul,h₁,zero_mul,add_zero] at h₂
  exact left_ne_zero_of_mul h₂

theorem Orbit.fee {h:ℕ} (h₀:Orbit Γ g T h)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hh:Low F d b l) (hn:F≠0) (he:∀z∈Γ,track (g z) 0 (T z) F=0) :
    Γ.card≤2*(2*194310)^2*(d+(h/2+1)*(b+l)) := by
  obtain ⟨P,Q,hP,hQ,hv,hq⟩:=h₀
  have hx:Prime (MvPolynomial.X 2:Poly k):=prime_X
  have hr:IsRelPrime (MvPolynomial.X 2) F := by
    apply hx.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hz
    have :=degree_dvd hz hn 2
    simp [hh.free] at this
  have hy:∀i,degreeOf i (MvPolynomial.X 2:Poly k)≤(![0,0,1,0]:Rect) i := by
    intro i;fin_cases i <;> simp [degreeOf_X]
  have hz:∀i,degreeOf i F≤(![d,b,0,l]:Rect) i := by
    intro i
    fin_cases i
    · exact hh.y
    · exact hh.v
    · exact hh.free.le
    · exact hh.t
  have ht:=cycle_transfer (S:=fun _ => 0) hN hA hs hi hd (Orbit.cycle hP hQ) hx.ne_zero hn hr hy hz
    (by intros; simp [track]) hv hq he
  exact ht.trans (le_of_eq (by simp [mix,Aster71.Plane.Cubic.Grid.Arc.four];ring))
end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}

theorem exposed_size (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2) :
    44000000000000000≤(Exposed Γ g S T Q).card := by
  let m:=weightedTotalDegree Cramer.total F
  have h₁:2≤m:=h.total_bounds.1
  have h₂:m≤173:=h.total_bounds.2
  let Λ:=Γ.filter fun z => track (g z) (S z) (T z) Q=0
  have hΛ:Λ⊆Γ:=filter_subset ..
  have hc:Λ.card+(Exposed Γ g S T Q).card=Γ.card :=
    card_filter_add_card_filter_not ..
  by_contra ht
  have hx:=h.count
  have hb:bound m m 2 1 < Λ.card := by
    unfold bound
    omega
  have hh:Old F m 2 1 :=
    (Cramer.size_iff ..).mpr ⟨le_rfl,h.velocity.le,h.first.le,h.second.le⟩
  have hQ:Old Q m 2 1 := by
    intro u hu
    have hm:=p.right u hu
    change _≤m ∧ _ at hm
    omega
  have hu:=h.toSample.trim hΛ
  have hd:=narrow_force hu.size hu.marks hu.sites hu.inj hu.degrees m m 2 1
    (by omega) h.prime (Cramer.Circle.four_bound hh) (Cramer.Circle.four_bound hQ)
    (h.equation.trim hΛ) (fun z hz => h.smooth z (hΛ hz))
    (fun z hz => (mem_filter.mp hz).2) hb
  have :=degree_dvd hd p.live 2
  rw [p.right.free,h.first] at this
  omega

theorem scene_label (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13) : 0<degreeOf 3 G := by
  by_contra! hn
  have hwide:limited 13 2 0 G := (size_iff ..).mpr ⟨hd,hh.le,hn⟩
  have hh':=Orbit.create (S:=fun _ => 0) hwide Dp p.linear p.runs
    (p.live_slope h.equation (scene_slope h)) (.inr rfl)
  have hx:Low (MvPolynomial.X 3:Poly k) 0 0 1 := by
    intro i hi
    rw [support_X,mem_singleton] at hi
    subst i
    simp [Finsupp.single_apply]
  have hs:Exposed Γ g S T Q⊆Γ :=filter_subset ..
  have hu:=h.toSample.trim hs
  have ht:=hh'.fee hu.size hu.marks hu.sites hu.inj hu.degrees hx (X_ne_zero _)
    (by intro z hz;simp [track])
  have :=exposed_size h p
  omega

theorem scene_scope (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤d) {D B L:ℕ}
    (ha:D+B/2*d+(d/2+1)*(B+(L+2*(B/2)))≤145000) :
    Sieve.Cuts (Exposed Γ g S T Q) g T G D B L := by
  have ht:=((size_iff ..).mp p.size).2.2
  have hwide:limited d 2 2 G := (size_iff ..).mpr ⟨hd,hh.le,ht⟩
  have hh':=Orbit.create hwide Dp p.linear p.runs
    (p.live_slope h.equation (scene_slope h)) (Or.inl rfl)
  apply cuts_low p.prime p.linear le_rfl hd hh.le ht p.runs
  intro F hF h0
  by_contra hn
  have hs:Exposed Γ g S T Q⊆Γ:=filter_subset ..
  have hu:=h.toSample.trim hs
  have he:∀z∈Exposed Γ g S T Q,track (g z) 0 (T z) F=0 := by
    intro z hz
    specialize h0 z hz
    rw [see,hF.equal _ _ 0] at h0
    exact h0
  have hu':=hh'.fee hu.size hu.marks hu.sites hu.inj hu.degrees hF hn he
  simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hu'
  have :=exposed_size h p
  omega
end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
variable {k ι α:Type} [Field k] [CharP k 2130706433] {P Q F G:Poly k}
  {g:ι→Polynomial k} {S T:ι→k} {Γ:Finset ι} {I:Finset α}
  {site value:α→k} {d b l:ℕ}

def Plain (P:Poly k) (d:ℕ) := degreeOf 3 P=0 ∧ ∀i,degreeOf i P≤d

theorem Plain.more (hp:Plain P d) (hd:d≤b) : Plain P b :=
  ⟨hp.1,fun i => (hp.2 i).trans hd⟩

theorem Plain.mul (hp:Plain P d) (hq:Plain Q b) : Plain (P*Q) (d+b) :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [hp.1,hq.1])),
    fun i => (degreeOf_mul_le ..).trans (Nat.add_le_add (hp.2 i) (hq.2 i))⟩

theorem Plain.pow (hp:Plain P d) (n:ℕ) : Plain (P^n) (n*d) :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by rw [hp.1];simp)),
    fun i => (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hp.2 i))⟩

theorem Plain.sub (hp:Plain P d) (hq:Plain Q d) : Plain (P-Q) d :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (by rw [hp.1,hq.1];omega)),
    fun i => (degreeOf_sub_le ..).trans (max_le (hp.2 i) (hq.2 i))⟩

theorem Plain.neg (hp:Plain P d) : Plain (-P) d := by
  simpa [Plain] using hp

theorem plain_sum {κ:Type} {J:Finset κ} {f:κ→Poly k}
    (h:∀i∈J,Plain (f i) d) : Plain (∑i∈J,f i) d := by
  constructor
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans
      (Finset.sup_le fun i hi => (h i hi).1.le))
  intro i
  exact (degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => (h j hj).2 i)

def startTerm (c:Polynomial k) (u:Fin 4→₀ℕ) : Poly k :=
  C c*MvPolynomial.X 0^(u 0)*MvPolynomial.X 1^(u 1)*MvPolynomial.X 2^(u 2)

theorem startTerm_eq (c:Polynomial k) (u:Fin 4→₀ℕ) :
    monomial u c=startTerm c u * MvPolynomial.X 3^(u 3) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four]
  unfold startTerm
  ring

theorem plain_start (c:Polynomial k) (u:Fin 4→₀ℕ)
    (h₀:u 0≤d) (h₁:u 1≤d) (h₂:u 2≤d) : Plain (startTerm c u) d := by
  have h (i:Fin 4) :
      degreeOf i (startTerm c u)≤![u 0,u 1,u 2,0] i := by
    apply (degreeOf_mul_le ..).trans
    apply (Nat.add_le_add (degreeOf_mul_le ..) (degreeOf_pow_le ..)).trans
    apply (Nat.add_le_add (Nat.add_le_add (degreeOf_C_mul_le ..) (degreeOf_pow_le ..)) le_rfl).trans
    apply (Nat.add_le_add (Nat.add_le_add (degreeOf_pow_le ..) le_rfl) le_rfl).trans
    fin_cases i <;> simp [degreeOf_X]
  exact ⟨Nat.eq_zero_of_le_zero (h 3),fun i => (h i).trans (by fin_cases i <;> simpa)⟩

theorem plain_degree (hf:Plain F d) : limited (3*d) (3*d) 0 F := by
  intro i hi
  have h₀: i 0 ≤ d := (monomial_le_degreeOf _ hi).trans (hf.2 _)
  have h₁: i 1 ≤ d := (monomial_le_degreeOf _ hi).trans (hf.2 _)
  have h₂: i 2 ≤ d := (monomial_le_degreeOf _ hi).trans (hf.2 _)
  have h₃: i 3 ≤ 0 := (monomial_le_degreeOf _ hi).trans hf.1.le
  omega

theorem front_parts (hh:limited d b 1 G) (ht:degreeOf 3 G=1) :
    ∃A B:Poly k,G=A+B*MvPolynomial.X 3 ∧ Plain A d ∧ Plain B d ∧ B≠0 := by
  let part (j:ℕ) (u:Fin 4→₀ℕ) := if u 3=j then startTerm (G.coeff u) u else 0
  let M (j:ℕ):=∑u∈G.support,part j u
  have hm (j:ℕ):Plain (M j) d := by
    apply plain_sum
    intro u hu
    specialize hh u hu
    unfold part
    split
    · exact plain_start _ _ (by omega) (by omega) (by omega)
    simp [Plain]
  have he:G=M 0+M 1*MvPolynomial.X 3 := by
    unfold M
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    conv_lhs => rw [G.as_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hl:=hh u hu
    rw [startTerm_eq]
    rcases (show u 3=0 ∨ u 3=1 by omega) with hz|hz <;> simp [part,hz]
  refine ⟨M 0,M 1,he,hm _,hm _,?_⟩
  intro hz
  rw [he,hz,zero_mul,add_zero,(hm 0).1] at ht
  omega

def thirdClear (P Q F:Poly k) :=
  ∑ u∈F.support,startTerm (F.coeff u) u * (-P)^u 3 * Q^(2-u 3)

theorem clear_degree (hf:F.totalDegree≤18) (ht:degreeOf 3 F=2)
    (hp:Plain P 27) (hq:Plain Q 27) :
    Plain (thirdClear P Q F) 72 := by
  apply plain_sum
  intro u hu
  have hh (i:Fin 4) : u i≤18 := (monomial_le_degreeOf _ hu).trans
    ((degreeOf_le_totalDegree _ _).trans hf)
  have hx:u 3 ≤ 2 := (monomial_le_degreeOf _ hu).trans ht.le
  exact (((plain_start _ _ (hh _) (hh _) (hh _)).mul
      (hp.neg.pow (u 3))).mul (hq.pow _)).more (by omega)

theorem clear_dvd (ht:degreeOf 3 F=2) :
    P+Q*MvPolynomial.X 3∣Q^2*F-thirdClear P Q F := by
  unfold thirdClear
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro u hu
  have hn:u 3≤2 := (monomial_le_degreeOf _ hu).trans ht.le
  have hw:P+Q*MvPolynomial.X 3∣Q*MvPolynomial.X 3-(-P) := by rw [sub_neg_eq_add,add_comm]
  have hd:=sub_dvd_pow_sub_pow (Q*MvPolynomial.X 3) (-P) (u 3)
  have ha:=dvd_mul_of_dvd_right (hw.trans hd) (startTerm (F.coeff u) u * Q^(2-u 3))
  rw [startTerm_eq]
  convert ha using 1
  rw [show Q^2=Q^(2-u 3)*Q^(u 3) by rw [←pow_add,Nat.sub_add_cancel hn]]
  ring
end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
variable {k ι α:Type} [Field k] [CharP k 2130706433] {P Q F G:Poly k}
  {g:ι→Polynomial k} {S T:ι→k} {Γ:Finset ι} {I:Finset α}
  {site value:α→k} {d b l:ℕ}

def triple (y:Polynomial k) (z:Polynomial k) : Poly k →+* Polynomial k :=
  eval ![y,y.derivative,y.derivative.derivative,z]
def third (y:Polynomial k) := triple y y.derivative.derivative.derivative

theorem Plain.eval (hf:Plain F d) (y z w:Polynomial k) : triple y z F=triple y w F := by
  conv_lhs => rhs;rw [F.as_sum]
  conv_rhs => rhs;rw [F.as_sum]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht:i 3=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hi).trans hf.1.le)
  simp [triple,eval_monomial,Fin.prod_univ_four,ht]

theorem clear_nonzero (hf:Prime F) (ht:degreeOf 3 F=2)
    (hp:degreeOf 3 P=0) (hq:degreeOf 3 Q=0) (hn:Q≠0) :
    thirdClear P Q F≠0 := by
  intro hz
  have h₁:=clear_dvd (P:=P) (Q:=Q) ht
  rw [hz,sub_zero] at h₁
  have hd:pderiv 3 (P+Q*MvPolynomial.X 3)=Q := by
    rw [map_add,pderiv_mul,part_static hp,part_static hq,pderiv_X_self]
    ring
  have ht':P+Q*MvPolynomial.X 3≠0 := fun h => hn (by rw [←hd,h,map_zero])
  have ha:degreeOf 3 (P+Q*MvPolynomial.X 3)≤1 := by
    apply (degreeOf_add_le ..).trans
    apply max_le (by omega)
    exact (degreeOf_mul_le ..).trans (by simp [hq])
  obtain ⟨R,hR⟩:=h₁
  have h₂:F∣(P+Q*MvPolynomial.X 3)*R := hR ▸ dvd_mul_left F (Q^2)
  have h₃:F∣R := (hf.dvd_or_dvd h₂).resolve_left (by
    intro he
    have hu:=degree_dvd he ht' 3
    omega)
  obtain ⟨M,rfl⟩:=h₃
  have he:Q^2=(P+Q*MvPolynomial.X 3)*M := mul_right_cancel₀ hf.ne_zero (by
    rw [hR];ring)
  have hu:=degree_dvd (show P+Q*MvPolynomial.X 3∣Q^2 from ⟨M,he⟩) (pow_ne_zero 2 hn) 3
  have hw:degreeOf 3 (P+Q*MvPolynomial.X 3)=0 := Nat.eq_zero_of_le_zero
    (hu.trans ((degreeOf_pow_le ..).trans (by simp [hq])))
  exact hn (by rw [←hd,part_static hw])

theorem third_conflict (hc:Cuts Γ g T G 216 216 0) (hg:0<degreeOf 3 G)
    (hf:Prime F) (ht:degreeOf 3 F=2) (hw:F.totalDegree≤18)
    (hp:Plain P 27) (hq:Plain Q 27) (hn:Q≠0)
    (he:∀z∈Γ,third (g z) F=0)
    (hj:∀z∈Γ,third (g z) (P+Q*MvPolynomial.X 3)=0) : False := by
  have h₀:=clear_degree hw ht hp hq
  have hv:∀z∈Γ,see g T (thirdClear P Q F) z=0 := by
    intro z hz
    have ht':see g T (thirdClear P Q F) z=third (g z) (thirdClear P Q F) :=
      h₀.eval (g z) _ _
    rw [ht']
    have hm:=map_dvd (third (g z)) (clear_dvd (P:=P) (Q:=Q) ht)
    rwa [hj z hz,zero_dvd_iff,map_sub,map_mul,he z hz,mul_zero,zero_sub,neg_eq_zero] at hm
  have hd:=hc _ (plain_degree h₀) hv
  have h₁:=degree_dvd hd (clear_nonzero hf ht hp.1 hq.1 hn) 3
  rw [h₀.1] at h₁
  omega
end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
variable {k ι α:Type} [Field k] [CharP k 2130706433] {P Q F G:Poly k}
  {g:ι→Polynomial k} {S T:ι→k} {Γ:Finset ι} {I:Finset α}
  {site value:α→k} {d b l:ℕ}

def secondDrift (F:Poly k) := dx F + MvPolynomial.X 1 * pderiv 0 F + MvPolynomial.X 2 * pderiv 1 F

theorem Plain.part (hf:Plain F d) (j:Fin 4) : Plain (pderiv j F) d :=
  ⟨Nat.eq_zero_of_le_zero ((part_bound ..).trans (by rw [hf.1];omega)),
    fun i => (part_bound ..).trans ((Nat.sub_le ..).trans (hf.2 i))⟩

theorem Plain.forward (hf:Plain F d) : Plain (secondDrift F) (d+1) := by
  have hh (i:Fin 4) : degreeOf i (secondDrift F) ≤ degreeOf i F+(if i=3 then 0 else 1) := by
    unfold secondDrift
    apply (degreeOf_add_le ..).trans
    apply max_le
    · apply (degreeOf_add_le ..).trans
      apply max_le ((dx_bound ..).trans (by omega))
      apply (degreeOf_mul_le ..).trans
      have :=part_bound F i 0
      fin_cases i <;> simp [degreeOf_X] at * <;>omega
    apply (degreeOf_mul_le ..).trans
    have :=part_bound F i 1
    fin_cases i <;> simp [degreeOf_X] at * <;>omega
  exact ⟨Nat.eq_zero_of_le_zero ((hh 3).trans (by simp [hf.1])),
    fun i => (hh i).trans ((Nat.add_le_add (hf.2 i) (by split <;>omega)))⟩

theorem chain_three (y:Polynomial k) (s:k) (F:Poly k) :
    (triple y (Polynomial.C s) F).derivative =
      triple y (Polynomial.C s) (dx F)+y.derivative * triple y (Polynomial.C s) (pderiv 0 F)+
      y.derivative.derivative * triple y (Polynomial.C s) (pderiv 1 F)+
      y.derivative.derivative.derivative * triple y (Polynomial.C s) (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [triple,dx_C]
  | add P Q ih jh =>
    rw [map_add,map_add,ih,jh,dx_add,map_add,map_add,map_add,map_add,map_add,map_add,map_add]
    ring
  | mul_X P i ih =>
    rw [map_mul,Polynomial.derivative_mul,ih,dx_mul_X,map_mul,pderiv_mul,pderiv_mul,pderiv_mul]
    fin_cases i <;> simp [triple,pderiv_X,Pi.single_apply] <;> ring

theorem Plain.along (hf:Plain F d) (y:Polynomial k) (s:k) :
    (triple y (Polynomial.C s) F).derivative =
      third y (secondDrift F)+y.derivative.derivative.derivative * third y (pderiv 2 F) := by
  rw [chain_three,third,←hf.forward.eval _ (Polynomial.C s),(hf.part 2).eval _ (Polynomial.C s) y.derivative.derivative.derivative]
  have hx:triple y (Polynomial.C s) (MvPolynomial.X 1)=y.derivative := by simp [triple]
  have hy:triple y (Polynomial.C s) (MvPolynomial.X 2)=y.derivative.derivative := by simp [triple]
  simp only [secondDrift,map_add,map_mul,hx,hy]

def ahead (P Q:Poly k) := Q*secondDrift P-P*secondDrift Q
def hinge (P Q:Poly k) := Q*pderiv 2 P-P*pderiv 2 Q

theorem jerk_step (hp:Plain P d) (hq:Plain Q d) (h:G=P+Q*MvPolynomial.X 3)
    (y:Polynomial k) (s:k) (he:triple y (Polynomial.C s) G=0) :
    third y (ahead P Q+hinge P Q*MvPolynomial.X 3)=0 := by
  have hx:triple y (Polynomial.C s) (MvPolynomial.X 3)=Polynomial.C s := by simp [triple]
  have hy:third y (MvPolynomial.X 3)=y.derivative.derivative.derivative := by simp [third,triple]
  rw [h,map_add,map_mul,hx] at he
  have ha:=congrArg Polynomial.derivative he
  rw [map_add,Polynomial.derivative_mul,Polynomial.derivative_C,hp.along,hq.along,map_zero] at ha
  have hv:triple y (Polynomial.C s) P = third y P := hp.eval _ _ _
  have hw:triple y (Polynomial.C s) Q = third y Q := hq.eval _ _ _
  rw [hv,hw] at he
  simp only [ahead,hinge,map_add,map_sub,map_mul,hy]
  linear_combination (third y Q)*ha -
    (third y (secondDrift Q)+y.derivative.derivative.derivative * third y (pderiv 2 Q))*he

theorem hinge_ne (hg:Prime G) (hw:degreeOf 2 G=1) (hs:degreeOf 3 G=1)
    (h:G=P+Q*MvPolynomial.X 3) (hq:degreeOf 3 Q=0) (hn:Q≠0) : hinge P Q≠0 := by
  intro he
  have hv: G∣Q*pderiv 2 G := by
    refine ⟨pderiv 2 Q,?_⟩
    rw [h,map_add,pderiv_mul,pderiv_X_of_ne (by decide:(3:Fin 4)≠2)]
    unfold hinge at he
    linear_combination he
  have hd:G∣pderiv 2 G := (hg.dvd_or_dvd hv).resolve_left (by
    intro hy
    have ht:=degree_dvd hy hn 3
    omega)
  have hc:=degree_dvd hd (Tag.part_live hw) 2
  have hh:=part_bound G 2 2
  simp [hw] at hc hh
  omega

theorem β_two (hg:Prime G) (hw:degreeOf 2 G=1)
    (ht:degreeOf 3 G=1) (hh:limited 13 2 1 G)
    (hz:∀z∈Γ,see g T G z=0) (hc:Cuts Γ g T G 216 216 0)
    (hf:Prime F) (hm:degreeOf 3 F=2) (hd:F.totalDegree≤18)
    (he:∀z∈Γ,third (g z) F=0) : False := by
  obtain ⟨P,Q,h,hp,hq,hn⟩:=front_parts hh ht
  exact third_conflict hc (by omega) hf hm hd
    ((hq.mul hp.forward).sub (hp.mul hq.forward))
    (((hq.mul (hp.part 2)).sub (hp.mul (hq.part 2))).more Dp)
    (hinge_ne hg hw ht h hq.1 hn) he (fun z hz' => jerk_step hp hq h (g z) (T z) (hz z hz'))
end Aster71.Plane.Jet
end
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial QuadTaylor QuadTaylor.FormalFlow
open scoped Classical
variable {k:Type} [Field k] {P Q:Form k} {H:Poly k}

theorem side_at (s:k) (y:Polynomial k) (F:Form k) :
    (sample s y F).derivative =
      sample s y (Rank.side F) + y.derivative.derivative * sample s y (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [Rank.side]
  | add P Q ih jh =>
    rw [map_add,map_add,ih,jh,Rank.side_add,map_add,map_add,map_add]
    ring
  | mul_X P i ih =>
    rw [map_mul,Polynomial.derivative_mul,ih,Rank.side,Rank.side,pderiv_mul,pderiv_mul,pderiv_mul]
    fin_cases i <;> simp [point,pderiv_X,Pi.single_apply] <;>ring

theorem full_at {s:k} {y:Polynomial k}
    (h:sample s y Q*y.derivative.derivative=sample s y P) :
    sample s y (Ray.chartJetFull P Q) = sample s y Q ^ 3*y.derivative.derivative.derivative := by
  have hd:=congrArg Polynomial.derivative h
  rw [Polynomial.derivative_mul,side_at,side_at] at hd
  simp only [Ray.chartJetFull,Ray.chartJet,map_sub,map_add,map_mul,map_pow,←h]
  linear_combination -(sample s y Q)^2*hd

theorem image_at (s:k) (y:Polynomial k) :
    FormalFlow.image (sample s y) y.derivative.derivative y.derivative.derivative.derivative =
      third y := by
  have hx:Polynomial.eval₂RingHom ((sample s y).comp C) (sample s y (MvPolynomial.X 0)) =
      RingHom.id (Polynomial k) := by
    apply Polynomial.ringHom_ext
    · intro c;simp
    simp [point]
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [FormalFlow.image,eval₂Hom_C,hx,third,triple,eval_C];rfl
  intro i
  fin_cases i <;> simp [FormalFlow.image,third,triple,point]

theorem third_source (h:FormalFlow P Q H) (hw:weightedTotalDegree Fin.val H≤7)
    {s:k} {y:Polynomial k}
    (he:sample s y Q*y.derivative.derivative=sample s y P)
    (hn:sample s y Q≠0) : third y H=0 := by
  have heq:=image_cleared hw (sample s y) _ _ he.symm (full_at he)
  rw [cleared_eq_zero h hw,map_zero,image_at] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero 6 hn)

end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}

theorem scene_two {H:Poly k} (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13)
    (hf:Prime H) (hm:degreeOf 3 H=2) (ht:H.totalDegree≤18)
    (he:∀z∈Γ,third (g z) H=0) : degreeOf 3 G=2 := by
  have h₁:=scene_label h p hh hd
  have h₂:=((size_iff ..).mp p.size).2.2
  by_contra hn
  exact β_two p.prime p.linear (by omega) ((size_iff ..).mpr ⟨hd,hh.le,by omega⟩)
    p.runs (scene_scope h p hh hd Dp) hf hm ht (fun z hz => he z (mem_filter.mp hz).1)

structure Original (Γ:Finset k) (g:k→Polynomial k) (H:Poly k) : Prop where
  prime : Prime H
  weight : weightedTotalDegree Fin.val H≤6
  degree : H.totalDegree≤18
  last : degreeOf 3 H=2
  solution : ∀z∈Γ, third (g z) H=0
  smooth : ∀z∈Γ, third (g z) (pderiv 3 H)≠0
end Aster71.Plane.Jet
end
end
section
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}

theorem clear_wide (hf:F.totalDegree≤18) (ht:degreeOf 3 F=2)
    (hp:Plain P 520) (hq:Plain Q 520) :
    Plain (thirdClear P Q F) 1058 := by
  apply plain_sum
  intro u hu
  have hh (i:Fin 4) : u i≤18 := (monomial_le_degreeOf _ hu).trans
    ((degreeOf_le_totalDegree _ _).trans hf)
  have hx:u 3 ≤ 2 := (monomial_le_degreeOf _ hu).trans ht.le
  exact (((plain_start _ _ (hh _) (hh _) (hh _)).mul
      (hp.neg.pow (u 3))).mul (hq.pow _)).more (by omega)

variable {ι:Type} {γ:Finset ι} {f:ι→Polynomial k} {τ:ι→k}
theorem wide_conflict (hc:Cuts γ f τ G 3174 3174 0) (hg:0<degreeOf 3 G)
    (hf:Prime F) (ht:degreeOf 3 F=2) (hw:F.totalDegree≤18)
    (hp:Plain P 520) (hq:Plain Q 520) (hn:Q≠0)
    (he:∀z∈γ,third (f z) F=0)
    (hj:∀z∈γ,third (f z) (P+Q*MvPolynomial.X 3)=0) : False := by
  have h₀:=clear_wide hw ht hp hq
  have hv:∀z∈γ,see f τ (thirdClear P Q F) z=0 := by
    intro z hz
    have ht':see f τ (thirdClear P Q F) z=third (f z) (thirdClear P Q F) :=
      h₀.eval (f z) _ _
    rw [ht']
    have hm:=map_dvd (third (f z)) (clear_dvd (P:=P) (Q:=Q) ht)
    rwa [hj z hz,zero_dvd_iff,map_sub,map_mul,he z hz,mul_zero,zero_sub,neg_eq_zero] at hm
  have hd:=hc _ (plain_degree h₀) hv
  have h₁:=degree_dvd hd (clear_nonzero hf ht hp.1 hq.1 hn) 3
  rw [h₀.1] at h₁
  omega

def Witnessed (Γ:Finset k) (g:k→Polynomial k) : Prop :=
  (∀ {P:Poly k},Plain P 520 → (∀z∈Γ,third (g z) P=0) → P=0) ∧
  (∀ {P Q:Poly k},Plain P 520 → Plain Q 520 →
     (∀z∈Γ,third (g z) (P+Q*MvPolynomial.X 3)=0) → Q=0)

theorem witnessed_scene {H:Poly k} (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13)
    (hf:Original Γ g H) : Witnessed Γ g := by
  have hg:=scene_label h p hh hd
  constructor
  · intro A hA he
    have hc:=scene_scope h p hh hd (D:=1560) (B:=1560) (L:=0) Dp
    have ht:=hc A (plain_degree hA) (fun z hz =>
      (hA.eval (g z) _ _).trans (he z (mem_filter.mp hz).1))
    by_contra ha
    have hs:=degree_dvd ht ha 3
    rw [hA.1] at hs
    omega
  · intro A B hA hB he
    by_contra hb
    exact wide_conflict (scene_scope h p hh hd Dp) hg hf.prime hf.last hf.degree
      hA hB hb (fun z hz => hf.solution z (mem_filter.mp hz).1)
      (fun z hz => he z (mem_filter.mp hz).1)
end Aster71.Plane.Jet
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B M N:Poly k}
def Base (A:Poly k) := Plain A 171 ∧ degreeOf 2 A=0
def Still (A:Poly k) := Base A ∧ degreeOf 1 A=0

def minor (A B:Poly k) := A * secondDrift B - B * secondDrift A
def panel (A B M:Poly k) := minor B M * secondDrift (secondDrift A) +
    minor M A * secondDrift (secondDrift B) + minor A B * secondDrift (secondDrift M)

theorem add_plain (hp:Plain P d) (hq:Plain Q d) : Plain (P+Q) d :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [hp.1,hq.1];simp)),
    fun i => (degreeOf_add_le ..).trans (max_le (hp.2 i) (hq.2 i))⟩

theorem Base.front (hp:Base P) : pderiv 2 (secondDrift P)=pderiv 1 P := by
  have hx:degreeOf 2 (dx P)=0 := Nat.eq_zero_of_le_zero ((dx_bound ..).trans hp.2.le)
  have hy (i:Fin 4):degreeOf 2 (pderiv i P)=0 :=
    Nat.eq_zero_of_le_zero ((part_bound ..).trans ((Nat.sub_le ..).trans hp.2.le))
  rw [secondDrift,map_add,map_add,part_static hx,pderiv_mul,pderiv_mul,
    part_static (hy 0),part_static (hy 1),pderiv_X_self]
  simp [pderiv_X,Pi.single_apply]

theorem minor_ready (hp:Base P) (hq:Base Q) : Plain (minor P Q) 343 :=
  (hp.1.mul hq.1.forward).sub (hq.1.mul hp.1.forward)

theorem panel_ready (ha:Base A) (hb:Base B) (hm:Base M) : Plain (panel A B M) 516 :=
  add_plain (add_plain ((minor_ready hb hm).mul ha.1.forward.forward)
    ((minor_ready hm ha).mul hb.1.forward.forward)) ((minor_ready ha hb).mul hm.1.forward.forward)

theorem Base.first (hp:Base P) (y:Polynomial k) :
    (third y P).derivative=third y (secondDrift P) := by
  rw [third, ←hp.1.eval y (Polynomial.C 0), hp.1.along _ 0,part_static hp.2,map_zero,mul_zero,add_zero]
  rfl

theorem Base.next (hp:Base P) (y:Polynomial k) :
    (third y P).derivative.derivative =
      third y (secondDrift (secondDrift P)) + y.derivative.derivative.derivative *
        third y (pderiv 1 P) := by
  rw [hp.first,third,←hp.1.forward.eval y (Polynomial.C 0),hp.1.forward.along _ 0,hp.front]
  rfl

theorem Still.next (hp:Still P) (y:Polynomial k) :
    (third y P).derivative.derivative = third y (secondDrift (secondDrift P)) := by
  rw [hp.1.next,part_static hp.2,map_zero,mul_zero,add_zero]

theorem Still.wedge (hp:Still P) (hq:Base Q) :
    pderiv 2 (minor P Q)=P*pderiv 1 Q := by
  rw [minor,map_sub,pderiv_mul,pderiv_mul,part_static hp.1.2,part_static hq.2,
    hp.1.front,hq.front,part_static hp.2]
  ring
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
local notation "pc" => Polynomial.C
variable {A B M N:Poly k}
structure Chart (Γ:Finset k) (g:k→Polynomial k) (A B M N:Poly k) : Prop where
  base : Base A
  one : Still B
  two : Still M
  last : Still N
  live : pderiv 1 A≠0
  run : ∀ z∈Γ,∃ r s t:k, third (g z) A +
    pc r * third (g z) B + pc s * third (g z) M + pc t * third (g z) N = 0

theorem Chart.roll (c:Chart Γ g A B M N) : Chart Γ g A M N B := by
  refine ⟨c.base,c.two,c.last,c.one,c.live,fun z hz => ?_⟩
  obtain ⟨r,s,t,h⟩:=c.run z hz
  refine ⟨s,t,r,?_⟩
  linear_combination h

theorem panel_roll : panel B M N=panel M N B := by
  unfold panel
  ring

theorem Chart.track (c:Chart Γ g A B M N) {z:k} (hz:z∈Γ) :
    ∃ t:k,third (g z) (panel A B M + (minor B M*pderiv 1 A)*MvPolynomial.X 3) +
      pc t * third (g z) (panel B M N)=0 := by
  obtain ⟨r,s,t,h⟩:=c.run z hz
  refine ⟨t,?_⟩
  have h₁:=congrArg Polynomial.derivative h
  simp only [map_add,map_zero,Polynomial.derivative_mul,Polynomial.derivative_C,
    zero_mul,zero_add] at h₁
  have h₂:=congrArg Polynomial.derivative h₁
  simp only [map_add,map_zero,Polynomial.derivative_mul,Polynomial.derivative_C,
    zero_mul,zero_add,c.base.next,c.one.next,c.two.next,c.last.next] at h₂
  rw [c.base.first,c.one.1.first,c.two.1.first,c.last.1.first] at h₁
  have hJ:third (g z) (MvPolynomial.X 3)=(g z).derivative.derivative.derivative := by simp [third,triple]
  simp only [panel,minor,map_add,map_sub,map_mul,hJ]
  let f:= third (g z)
  linear_combination
    (f (secondDrift B)*f (secondDrift (secondDrift M)) -
      f (secondDrift M)*f (secondDrift (secondDrift B))) * h +
    (f M * f (secondDrift (secondDrift B)) -
      f B * f (secondDrift (secondDrift M))) * h₁ +
    (f B * f (secondDrift M) - f M * f (secondDrift B)) * h₂

theorem Chart.annul (c:Chart Γ g A B M N) (hw:Witnessed Γ g)
    (h:panel B M N=0) : minor B M=0 := by
  have hd := hw.2 ((panel_ready c.base c.one.1 c.two.1).more Dp)
    (((minor_ready c.one.1 c.two.1).mul (c.base.1.part 1)).more Dp)
    (fun z hz => by
      obtain ⟨t,ht⟩:=c.track hz
      rwa [h,map_zero,mul_zero,add_zero] at ht)
  exact (mul_eq_zero.mp hd).resolve_right c.live

theorem Chart.vanish (c:Chart Γ g A B M N) (hw:Witnessed Γ g)
    (h:panel B M N=0) : B=0 := by
  have h₁:=c.annul hw h
  have h₂:=c.roll.roll.annul hw (by rw [panel_roll];exact h)
  have h₀:minor B A=0 := by
    apply hw.1 ((minor_ready c.one.1 c.base).more Dp)
    intro z hz
    obtain ⟨r,s,t,he⟩:=c.run z hz
    have hd:=congrArg Polynomial.derivative he
    simp only [map_add,map_zero,Polynomial.derivative_mul,Polynomial.derivative_C,
      zero_mul,zero_add,c.base.first,c.one.1.first,c.two.1.first,c.last.1.first] at hd
    have hm:=congrArg (third (g z)) h₁
    have hn:=congrArg (third (g z)) h₂
    simp only [minor,map_sub,map_mul,map_zero] at hm hn ⊢
    linear_combination third (g z) B * hd - third (g z) (secondDrift B)*he - pc s*hm + pc t*hn
  have hc:=c.one.wedge c.base
  rw [h₀,map_zero,eq_comm] at hc
  exact (mul_eq_zero.mp hc).resolve_right c.live

theorem Chart.full (c:Chart Γ g A B M N) (hw:Witnessed Γ g) : panel B M N≠0 := by
  intro h
  have hb:=c.vanish hw h
  have hm:=c.roll.vanish hw (by rw [←panel_roll];exact h)
  have hn:=c.roll.roll.vanish hw (by rw [panel_roll];exact h)
  have ha:A=0 := by
    apply hw.1 (c.base.1.more Dp)
    intro z hz
    obtain ⟨r,s,t,he⟩:=c.run z hz
    simpa [hb,hm,hn] using he
  exact c.live (by rw [ha,map_zero])
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 170000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
local notation "pc" => Polynomial.C
local notation "ε" => C ∘ Polynomial.C
variable {A B:Four k} {s t:k}

def clip (s t:k) (A:Four k) := Tag.slot 2 s (Tag.slot 3 t A)
def lift (s t:k) (A:Four k) := em (clip s t A)

theorem clip_limit (A:Four k) (s t:k) : Fixed (clip s t A) ∧
    degreeOf 0 (clip s t A)≤degreeOf 0 A ∧ degreeOf 1 (clip s t A)≤degreeOf 1 A := by
  have e (j:Fin 4) : degreeOf j (clip s t A) ≤ if j=2 then 0 else if j=3 then 0 else degreeOf j A := by
    apply (slot_degree ..).trans
    split
    · exact le_rfl
    · exact slot_degree ..
  exact ⟨⟨Nat.eq_zero_of_le_zero (e 2),Nat.eq_zero_of_le_zero (e 3)⟩, e 0,e 1⟩

theorem clip_still (h:Aster71.Plane.Cubic.Grid.Arc.Short A) (s t:k) : Still (lift s t A) := by
  obtain ⟨⟨h₂,h₃⟩,_,hy⟩:=clip_limit A s t
  have e (j:Fin 4) := Cramer.degree_embed (clip s t A) j
  have ht:degreeOf 3 (lift s t A)=0:=Nat.eq_zero_of_le_zero ((e 3).trans h₃.le)
  have hs:degreeOf 2 (lift s t A)=0:=Nat.eq_zero_of_le_zero ((e 2).trans h₂.le)
  have hv:degreeOf 1 (lift s t A)=0:=Nat.eq_zero_of_le_zero (e 1)
  refine ⟨⟨⟨ht,fun j=>?_⟩,hs⟩,hv⟩
  fin_cases j
  · exact (e 0).trans (hy.trans h.1)
  · exact hv.le.trans Dp
  · exact hs.le.trans Dp
  · exact ht.le.trans Dp

theorem clip_fixed (h:Fixed A) (s t:k) : clip s t A=A := by
  rw [clip,slot_fixed (.inr rfl) t h,slot_fixed (.inl rfl) s h]

theorem clip_evaluate (A:Four k) (y:Polynomial k) (s t:k) :
    third y (lift s t A)=applyTo y s t A := by
  induction A using MvPolynomial.induction_on with
  | C z => simp [lift,clip,Cramer.embed,Tag.slot,third,triple,applyTo]
  | add P Q hp hq => simp only [lift,clip,map_add] at *;rw [hp,hq]
  | mul_X P j hp =>
    simp only [lift,clip,map_mul] at *
    rw [hp]
    apply congrArg (fun z => applyTo y s t P * z)
    fin_cases j <;> simp [Cramer.embed,Tag.slot,third,triple,applyTo]

theorem clip_scalar (h:Pure A) (s t:k) : ∃u:k,clip s t A=C u := by
  obtain ⟨⟨h₂,h₃⟩,hx,hy⟩:=clip_limit A s t
  refine ⟨constantCoeff (clip s t A),?_⟩
  have hd:∀i,degreeOf i (clip s t A)=0 := by
    intro i
    fin_cases i
    · exact Nat.eq_zero_of_le_zero (hx.trans h.1.le)
    · exact Nat.eq_zero_of_le_zero (hy.trans h.2.le)
    · exact h₂
    · exact h₃
  apply MvPolynomial.ext
  intro u
  by_cases hu:u=0
  · subst u;simp [constantCoeff_eq]
  rw [coeff_C,if_neg (Ne.symm hu)]
  by_contra hn
  apply hu
  ext i
  exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans (hd i).le)
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
local notation "pc" => Polynomial.C
def cn (s:k) : Poly k := C (pc s)
variable {A:Four k} {s t:k}

theorem clip_affine (s:k) (i:Fin 4) (h:degreeOf i A≤1) :
    Tag.slot i s A = Tag.slot i 0 A+C s*(Tag.slot i 1 A-Tag.slot i 0 A) := by
  apply MvPolynomial.funext
  intro f
  rw [eval_slot,eval_interp f s h,map_add,map_mul,map_sub,eval_slot,eval_slot,eval_C]

theorem lift_affine (h:Aster71.Plane.Cubic.Grid.Arc.Short A) (s t:k) :
    lift s t A = lift 0 0 A +cn s * (lift 1 0 A-lift 0 0 A) +
      cn t * (lift 0 1 A-lift 0 0 A) +
      cn s * cn t * (lift 1 1 A-lift 0 1 A-lift 1 0 A+lift 0 0 A) := by
  have h₂ (i:k) : degreeOf 2 (Tag.slot 3 i A)≤1 := (slot_degree ..).trans
    ((if_neg (by decide : (2:Fin 4)≠3)).le.trans h.2.1)
  have hs:Tag.slot 2 s (C t : Four k)=C t := by simp [Tag.slot]
  have hm (j:k) : em (C j : Four k)=cn j := by simp [Cramer.embed,cn]
  unfold lift clip
  rw [clip_affine t 3 h.2.2,map_add,map_mul,map_sub,hs,clip_affine s 2 (h₂ 0),
    clip_affine s 2 (h₂ 1)]
  simp only [map_add,map_mul,map_sub,hm]
  ring


theorem shade_lim (h:Aster71.Plane.Cubic.Grid.Arc.Short A) {K:Four k} (hk:Pure K) (hs:Aster71.Plane.Cubic.Grid.Arc.Short K) (a b:k) :
    Aster71.Plane.Cubic.Grid.Arc.Short (clip a b K*A-K*clip a b A) := by
  have hl:=clip_limit K a b
  have hr:=clip_limit A a b
  refine ⟨?_,?_,?_⟩
  · exact (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add (hl.2.2.trans hk.2.le) h.1).trans Dp))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hk.2.le (hr.2.2.trans h.1)).trans Dp)))
  · exact (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hl.1.1.le h.2.1).trans Dp))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hs.2.1 hr.1.1.le).trans Dp)))
  · exact (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hl.1.2.le h.2.2).trans Dp))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hs.2.2 hr.1.2.le).trans Dp)))

def colS (A:Four k) := lift 1 0 A-lift 0 0 A
def colT (A:Four k) := lift 0 1 A-lift 0 0 A
def colU (A:Four k) := lift 1 1 A-lift 0 1 A-lift 1 0 A+lift 0 0 A

theorem subtract (hp:Still P) (hq:Still Q) : Still (P-Q) := by
  refine ⟨⟨hp.1.1.sub hq.1.1,?_⟩,?_⟩
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le hp.1.2.le hq.1.2.le))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le hp.2.le hq.2.le))

theorem columns (h:Aster71.Plane.Cubic.Grid.Arc.Short A) : Still (colS A) ∧ Still (colT A) ∧ Still (colU A) := by
  have he:=clip_still h
  refine ⟨subtract (he ..) (he ..),subtract (he ..) (he ..),?_⟩
  rw [show colU A=(lift 1 1 A-lift 0 1 A)-(lift 1 0 A-lift 0 0 A) by unfold colU;ring]
  exact subtract (subtract (he ..) (he ..)) (subtract (he ..) (he ..))

theorem shade_run (h:Aster71.Plane.Cubic.Grid.Arc.Short A) (a b s t:k) (hz:lift a b A=0) (y:Polynomial k) :
    third y (lift s t A)= pc (s-a)*third y (colS A)+pc (t-b)*third y (colT A)+
      pc (s*t-a*b)*third y (colU A) := by
  rw [lift_affine h] at hz ⊢
  have hc (z:k) : third y (cn z)=pc z:=by simp [cn,third,triple]
  have he:=congrArg (third y) hz
  simp only [map_mul,map_add,map_zero,hc] at he
  simp only [colS,colT,colU,map_add,map_mul,map_sub,hc] at he ⊢
  linear_combination he
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B M:Poly k}
local notation "pc" => Polynomial.C

def valve (A B M:Poly k) := M*MvPolynomial.X 1 ^2+B*MvPolynomial.X 1+A

theorem mul_pow_base (h:Still A) {n:ℕ} (hn:n≤2) : Base (A*MvPolynomial.X 1^n) := by
  have he (i:Fin 4) : degreeOf i (A*MvPolynomial.X 1^n)≤degreeOf i A+n*degreeOf i (MvPolynomial.X 1:Poly k) :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add le_rfl (degreeOf_pow_le ..))
  have hs:degreeOf 3 (A*MvPolynomial.X 1^n)=0:=Nat.eq_zero_of_le_zero ((he 3).trans
    (by simp [degreeOf_X,h.1.1.1]))
  have ht:degreeOf 2 (A*MvPolynomial.X 1^n)=0:=Nat.eq_zero_of_le_zero ((he 2).trans
    (by simp [degreeOf_X,h.1.2]))
  refine ⟨⟨hs,fun j => ?_⟩,ht⟩
  by_cases hj:j=1
  · subst j;apply (he 1).trans;simp [h.2];omega
  · exact (he j).trans (by simpa [degreeOf_X,hj,Ne.symm hj] using h.1.1.2 j)

theorem plus_base (hp:Base A) (hq:Base B) : Base (A+B) :=
  ⟨add_plain hp.1 hq.1,Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans
    (max_le hp.2.le hq.2.le))⟩

theorem valve_base (ha:Still A) (hb:Still B) (hm:Still M) : Base (valve A B M) := by
  have h:=mul_pow_base hb (n:=1) Dp
  rw [pow_one] at h
  exact plus_base (plus_base (mul_pow_base hm le_rfl) h) ha.1

theorem valve_live (ha:Still A) (hb:Still B) (hm:Still M) (hn:M≠0) :
    pderiv 1 (valve A B M)≠0 := by
  intro he
  have hx:=congrArg (pderiv 1) he
  simp only [valve,map_add,map_zero,pow_two,pderiv_mul,part_static ha.2,
    part_static hb.2,part_static hm.2,pderiv_X_self,part_static (show degreeOf 1 (1:Poly k)=0 by simp)] at hx
  have ht:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hf:(2:Poly k)≠0 := by
    rw [←map_ofNat C 2,←map_ofNat pc 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr ht)
  apply mul_ne_zero hf hn
  linear_combination hx

theorem valve_at (h:Surface F) (s t:k) (y:Polynomial k) :
    third y (valve (lift s t (rate F 0)) (lift s t (rate F 1)) (lift s t (rate F 2))) =
    track y s t F := by
  have hx:third y (MvPolynomial.X 1)=y.derivative:=by simp [third,triple]
  rw [h.visit,valve,map_add,map_add,map_mul,map_mul,map_pow,hx,
    clip_evaluate,clip_evaluate,clip_evaluate]

def shade (K A:Four k) (a b:k) := clip a b K*A-K*clip a b A
def top (F:Poly k) (a b:k) :=
  valve (lift a b (rate F 0)) (lift a b (rate F 1)) (lift a b (rate F 2))

theorem clip_mul (s t:k) (K D:Four k) :
    clip s t (K*D)=clip s t K*clip s t D := by simp [clip]
theorem clip_sub (s t:k) (K D:Four k) :
    clip s t (K-D)=clip s t K-clip s t D := by simp [clip]

theorem shade_zero (a b:k) (K Zeta:Four k) : lift a b (shade K Zeta a b)=0 := by
  rw [shade,lift,clip_sub,clip_mul,clip_mul,clip_fixed (clip_limit ..).1,
    clip_fixed (clip_limit ..).1,sub_self,map_zero]

theorem top_key {K D R:Four k} (hd:Fixed D) (hr:Fixed R)
    (h₁:rate F 1=K*D) (h₂:rate F 2=K*R) (a b s t:k) :
    lift s t K*top F a b+lift s t (shade K (rate F 0) a b)=
    lift a b K*top F s t := by
  unfold top valve
  rw [h₁,h₂]
  have he (Zeta:Four k) (hZ:Fixed Zeta) (x y:k) : lift x y (K*Zeta)=lift x y K*em Zeta := by
    rw [lift,clip_mul,clip_fixed hZ,map_mul]
    rfl
  rw [he D hd,he D hd,he R hr,he R hr]
  have hh : lift s t (shade K (rate F 0) a b)=
      lift a b K * lift s t (rate F 0)-lift s t K*lift a b (rate F 0) := by
    rw [shade,lift,clip_sub,clip_mul,clip_mul,clip_fixed (clip_limit ..).1,
      clip_fixed (clip_limit ..).1,map_sub,map_mul,map_mul]
    rfl
  rw [hh];ring

theorem top_still (h:Surface F) (a b:k) : Base (top F a b) :=
  valve_base (clip_still (h.short 0) ..) (clip_still (h.short 1) ..) (clip_still (h.short 2) ..)

theorem top_live (h:Scene Γ g S T I site value F) {z:k} (hz:z∈Γ) :
    lift (S z) (T z) (rate F 2)≠0 := by
  intro he
  have hn:=h.regular z hz
  have hv:= (veldeg F).trans h.velocity
  rw [Aster71.Plane.Cubic.Grid.Arc.lead,Polynomial.leadingCoeff,hv,←rate,
    ←clip_evaluate,he,map_zero] at hn
  exact hn rfl
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 235000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {K D R:Four k}
local notation "pc" => Polynomial.C

theorem top_scalar (hk:Pure K) (s t:k) : ∃u:k,lift s t K=cn u := by
  obtain ⟨u,hu⟩:=clip_scalar hk s t
  exact ⟨u,by rw [lift,hu];simp [Cramer.embed,cn]⟩

theorem chart_top (h:Scene Γ g S T I site value F) (hk:Pure K) (hd:Fixed D) (hr:Fixed R)
    (h₁:rate F 1=K*D) (h₂:rate F 2=K*R)
    (a b:k) (ha:lift a b (rate F 2)≠0) :
    let Zeta:=shade K (rate F 0) a b
    Chart Γ g (top F a b) (colS Zeta) (colT Zeta) (colU Zeta) := by
  let Zeta:=shade K (rate F 0) a b
  have hb:K*R≠0 := h₂ ▸ h.rate_ne
  have hl:Aster71.Plane.Cubic.Grid.Arc.Short (K*R) := h₂ ▸ h.bounds.short 2
  have ht: K∣K*R:=dvd_mul_right ..
  have hs:Aster71.Plane.Cubic.Grid.Arc.Short K:=⟨(small_factor ht hb _).trans hl.1,(small_factor ht hb _).trans hl.2.1,
    (small_factor ht hb _).trans hl.2.2⟩
  have hu:Aster71.Plane.Cubic.Grid.Arc.Short Zeta:=shade_lim (h.bounds.short 0) hk hs a b
  obtain ⟨hs₀,ht₀,hu₀⟩:=columns hu
  refine ⟨top_still h.bounds a b,hs₀,ht₀,hu₀,
    valve_live (clip_still (h.bounds.short 0) ..) (clip_still (h.bounds.short 1) ..)
      (clip_still (h.bounds.short 2) ..) ha,fun z hz=> ?_⟩
  let s:=S z
  let t:=T z
  obtain ⟨u,he⟩:=top_scalar hk s t
  have hn:u≠0 := by
    intro hu
    have ht:=top_live h hz
    apply ht
    rw [h₂,lift,clip_mul,map_mul]
    change lift s t K * _=0
    rw [he,hu,cn,map_zero,map_zero,zero_mul]
  have hy:third (g z) (top F s t)=0 := (valve_at h.bounds s t (g z)).trans (h.equation z hz)
  have hm:=congrArg (third (g z)) (top_key hd hr h₁ h₂ a b s t)
  rw [he,map_add,map_mul,map_mul,hy,mul_zero,show third (g z) (cn u)=pc u by simp [third,cn,triple],
    shade_run hu a b s t (shade_zero a b K (rate F 0))] at hm
  refine ⟨(s-a)/u,(t-b)/u,(s*t-a*b)/u,?_⟩
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hn)
  have hx (v:k) : pc u * pc (v/u)=pc v := by rw [←map_mul,mul_div_cancel₀ _ hn]
  rw [mul_zero,mul_add,mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,hx,hx,hx]
  linear_combination hm

theorem rank_top (h:Scene Γ g S T I site value F) (hw:Witnessed Γ g)
    (hk:Pure K) (hd:Fixed D) (hr:Fixed R)
    (h₁:rate F 1=K*D) (h₂:rate F 2=K*R)
    (a b:k) (ha:lift a b (rate F 2)≠0) :
    let Zeta:=shade K (rate F 0) a b
    panel (colS Zeta) (colT Zeta) (colU Zeta) ≠0 :=
  (chart_top h hk hd hr h₁ h₂ a b ha).full hw

end Aster71.Plane.Jet.Panel
end
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {i j:Fin 4} {A B K D U V P Q:Four k} {a b:Axis k}

theorem pull_live_last (a:Axis k) (hb:Light b) (hA:AxisPair A) (hB:AxisPair B)
    (hn:wr 3 A B≠0) : wr 3 (pull a b A) (pull a b B) ≠ 0 := by
  have hs : (2:Fin 4)≠3 := by decide
  intro he
  have ht:=twist_subset (Ne.symm hs) a ((twist_degree b hs A).trans hA.1)
    ((twist_degree b hs B).trans hB.1) he
  rw [wr_twist b hA.2 hB.2] at ht
  exact mul_ne_zero (hb.nonzero _) hn ht

def LastAxis (U V P:Four k) := wr 3 (transport U V P) P=0

theorem wr_transport_tail (hu:Fixed U) (hv:Fixed V) (P:Four k) :
    wr 3 (transport U V P) P = 2*V*curl 3 0 P-U*curl 3 1 P := by
  have hc:pderiv 3 (2:Four k)=0 := by rw [←map_ofNat C 2,pderiv_C]
  simp only [transport,wr,curl,map_sub,pderiv_mul,hc,hu.still (.inr rfl),hv.still (.inr rfl)]
  ring

theorem central_tail (hb:Light b) (hA:AxisPair A) (hK:AxisPair K)
    (hk:Pure K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hn:pull a b K*D*V≠0)
    (hf:flux 3 (pull a b A) (pull a b K*D*U) (pull a b K*D*V)=0) :
    LastAxis U V (centerPoly A K D U V) := by
  have hc:=axis_center hA hK hd hu hv
  by_contra he
  apply pull_live_last a hb (hc.transported hu hv) hc he
  rw [pull,pull,←twist_transport b (.inr rfl) hu hv,←twist_transport a (.inl rfl) hu hv,
    wr_transport_tail hu hv,twist_center b (.inr rfl) hd hu hv,twist_center a (.inl rfl) hd hu hv]
  exact reduce_flux (.inr rfl) (hk.pull a b) hd hv hn hf

structure DoubleShape (F:Poly k) : Prop where
  form : ∃ K J U G R:Four k, Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed G ∧ Fixed R ∧
    degreeOf 1 R=0 ∧ IsRelPrime U (G*R) ∧
    rate F 1=K*(G*J)*U ∧ rate F 2=K*(G*J)*(G*R) ∧
    LastAxis U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R)) ∧
    Central U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R))


variable {L:Four k} {ξ:k}
theorem DoubleShape.shape (hs:DoubleShape F) : Shape F := by
  obtain ⟨K,J,U,G,R,hK,hJ,hU,hG,hR,hr,hc,h₁,h₂,_,he⟩:=hs.form
  exact ⟨K,J,U,G,R,hK,hJ,hU,hG,hR,hr,hc,h₁,h₂,he⟩
theorem MatchUp.double_shape {P Q H:Four k}
    (h:MatchUp ξ a b F A B L) (hf:Scene Γ g S T I site value F)
    (hd:weightedTotalDegree total F≤16) (ha:Light a) (hb:Light b)
    (hu:B=H*P) (hv:L=H*Q) (hp:Fixed P) (hq:Fixed Q)
    (he:∀ i j:Fin 4,i=2 ∨ i=3 → j=0 ∨ j=1 → affine i j A L=0)
    (hflux:flux 2 A B L=0) (htail:flux 3 A B L=0) : DoubleShape F := by
  obtain ⟨K,D,U,V,hK,hD,hU,hV,hcop,h₁,h₂⟩ := (h.layout hf hd ha hb hu hv hp hq he).form
  have hnl:K*D*V≠0 := h₂ ▸ hf.rate_ne
  have hnk := left_ne_zero_of_mul (left_ne_zero_of_mul hnl)
  have hnd := right_ne_zero_of_mul (left_ne_zero_of_mul hnl)
  have hnv := right_ne_zero_of_mul hnl
  have hh : Aster71.Plane.Cubic.Grid.Arc.Short (K*D*V) := by rw [←h₂]; exact hf.bounds.short 2
  have hs := pure_width hnk hnl hh
  have ht:=pull_ne_zero hnk hs a b
  have hf' := h.flux_zero (.inl rfl) hflux
  unfold echo at hf'
  rw [h₁,h₂,fixed_pull a b hD hU,fixed_pull a b hD hV] at hf'
  have hinv := det_invariant (.inl rfl) (hK.pull a b) hD hU hV
    (mul_ne_zero (mul_ne_zero ht hnd) hnv) hf'
  have hm : wr 2 (rate F 1) (rate F 2)=0 := by
    rw [wr,←h.slope hf hd hu hv hp hq (.inl rfl),mul_comm (rate F 1),sub_self]
  have hl := bottom_live hf (.inl rfl) hm
  rw [h₂] at hl
  have hw := pull_live ha b (hf.bounds.short 0) hs (scale_wr hD hV hl)
  have hv0 := (small_factor (dvd_mul_left V (K*D)) hnl 1).trans hh.1
  have ha0 := (pull_degree a b (by decide : (1:Fin 4)≠2) Dp (rate F 0)).trans
    (hf.bounds.short 0).1
  obtain ⟨G,R,hg,⟨J,hj⟩,hr⟩ := invariant_scale (hK.pull a b) ht hnv hw
    (mobile_degree (hK.pull a b) hv0 ha0) hcop hinv
  have hJ : J∣D := by rw [hj];exact dvd_mul_left ..
  have hR : R∣V := by rw [hg];exact dvd_mul_left ..
  refine ⟨K,J,U,G,R,hK,hD.factor hnd hJ,hU,hV.factor hnv ⟨R,hg⟩,
    hV.factor hnv hR,hr,?_,?_,?_,?_,?_⟩
  · rw [←hg]; exact hcop
  · rw [←hj]; exact h₁
  · rw [←hj,←hg]; exact h₂
  · rw [←hj,←hg]
    have hlast:=h.flux_zero (.inr rfl) htail
    unfold echo at hlast
    rw [h₁,h₂,fixed_pull a b hD hU,fixed_pull a b hD hV] at hlast
    exact central_tail hb (hf.bounds.short 0).2 hs.2 hK hD hU hV
      (mul_ne_zero (mul_ne_zero ht hnd) hnv) hlast
  · rw [←hj,←hg]
    exact central_return ha (hf.bounds.short 0).2 hs.2 hK hD hU hV
      (mul_ne_zero (mul_ne_zero ht hnd) hnv) hf'

end Tag
end Aster71.Plane.Cubic.Grid.Arc
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B P₁ P₂ K M R :Four k} {i:Fin 4}

theorem joint_col (hA:degreeOf i A≤1) (hB:degreeOf i B≤1)
    (hw:wr i B A=0) (s:k) : A*Tag.slot i s B=B*Tag.slot i s A := by
  have h (Zeta:Four k) (hz:degreeOf i Zeta≤1) : Tag.slot i s Zeta =
      Tag.slot i 0 Zeta+C s*(Tag.slot i 1 Zeta-Tag.slot i 0 Zeta) := clip_affine s i hz
  rw [wr_affine hB hA] at hw
  rw [h A hA,h B hB]
  conv_lhs => lhs;rw [affine_eq hA]
  conv_rhs => lhs;rw [affine_eq hB]
  linear_combination (C s-MvPolynomial.X i)*hw

theorem joint_clip (hA:AxisPair A) (hB:AxisPair B)
    (hw:wr 2 B A=0) (ht:wr 3 B A=0) (s t:k) : A*clip s t B = B*clip s t A := by
  have h₃:=joint_col hA.2 hB.2 ht t
  have h₀:wr 2 (Tag.slot 3 t B) (Tag.slot 3 t A)=0 := by
    rw [wr,part_slot (by decide : (2:Fin 4)≠3),part_slot (by decide : (2:Fin 4)≠3),
      ←map_mul,←map_mul,←map_sub]
    rw [wr] at hw
    rw [hw,map_zero]
  have h₁:degreeOf 2 (Tag.slot 3 t A)≤1:=(slot_degree ..).trans
    ((if_neg (by decide : (2:Fin 4)≠3)).le.trans hA.1)
  have h₂:degreeOf 2 (Tag.slot 3 t B)≤1:=(slot_degree ..).trans
    ((if_neg (by decide : (2:Fin 4)≠3)).le.trans hB.1)
  have hh:=joint_col h₁ h₂ h₀ s
  by_cases he:Tag.slot 3 t A=0
  · by_cases ha:A=0
    · simp [clip,ha]
    rw [he,mul_zero] at h₃
    have hb:Tag.slot 3 t B=0:=(mul_eq_zero.mp h₃).resolve_left ha
    simp [clip,he,hb]
  · apply mul_left_cancel₀ he
    unfold clip
    linear_combination A*hh + (Tag.slot 2 s (Tag.slot 3 t A))*h₃

theorem joint_move (hA:AxisPair A) (hu:Fixed U) (hv:Fixed V)
    (hc:Central U V A) (ht:LastAxis U V A) (s t:k) :
    invariant U V A (clip s t A) := by
  have hh:=joint_clip hA (hA.transported hu hv) hc ht s t
  have he : Tag.transport U V (clip s t A)=clip s t (Tag.transport U V A) := by
    simp only [Tag.transport,clip,part_slot (by decide : (0:Fin 4)≠2),
      part_slot (by decide : (1:Fin 4)≠2),part_slot (by decide : (0:Fin 4)≠3),
      part_slot (by decide : (1:Fin 4)≠3),map_sub,map_mul,map_ofNat,
      slot_fixed (.inl rfl) _ hu,slot_fixed (.inl rfl) _ hv,slot_fixed (.inr rfl) _ hu,
      slot_fixed (.inr rfl) _ hv]
  rwa [invariant,he]

theorem linked (ha:A≠0) (hp:invariant U V A P₁) (hq:invariant U V A P₂) :
    invariant U V P₁ P₂ := by
  unfold invariant at *
  apply mul_left_cancel₀ ha
  linear_combination P₁*hq-P₂*hp

theorem tie_sub (hp:invariant U V A P₁) (hq:invariant U V A P₂) :
    invariant U V A (P₁-P₂) := by
  simp only [invariant,Tag.transport,map_sub] at *
  linear_combination hp-hq
end Aster71.Plane.Jet.Panel
end
end
section
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B K R:Four k}

def cs (A:Four k) := clip 1 0 A-clip 0 0 A
def ct (A:Four k) := clip 0 1 A-clip 0 0 A
def cu (A:Four k) := clip 1 1 A-clip 0 1 A-(clip 1 0 A-clip 0 0 A)

theorem colS_cs (A:Four k) : colS A=em (cs A) := by rw [cs,map_sub];rfl
theorem colT_ct (A:Four k) : colT A=em (ct A) := by rw [ct,map_sub];rfl
theorem colU_cu (A:Four k) : colU A=em (cu A) := by
  simp only [colU,lift,cu,map_sub]
  ring

theorem tie_scale {c:k} (hp:invariant U V A B) : invariant U V A (C c*B) := by
  simp only [invariant,Tag.transport,pderiv_mul,pderiv_C] at *
  linear_combination C c*hp

theorem shade_expand (hk:Pure K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (a b s t:k) (A:Four k) :
    -4*V*clip s t (shade K A a b) =
    clip a b K*clip s t (centerPoly A K D U V)-
    clip s t K*clip a b (centerPoly A K D U V) := by
  have hc (x y:k) :
      clip x y (centerPoly A K D U V)=centerPoly (clip x y A) (clip x y K) D U V := by
    have ht:clip x y (4:Four k)=4 := by rw [clip,map_ofNat,map_ofNat]
    have hu':clip x y (U^2)=U^2 := by rw [pow_two,clip_mul,clip_fixed hu]
    rw [centerPoly,clip_sub,clip_mul,clip_mul,clip_mul,clip_mul,clip_fixed hd,hu',ht,clip_fixed hv]
    rfl
  rw [shade,clip_sub,clip_mul,clip_mul,clip_fixed (clip_limit ..).1,
    clip_fixed (clip_limit ..).1,hc,hc]
  unfold centerPoly
  ring

theorem shade_tied (hA:AxisPair A) (hK:AxisPair K) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (a b s t:k) :
    invariant U V (centerPoly A K D U V) (-4*V*clip s t (shade K A a b)) := by
  have hf:=joint_move (axis_center hA hK hd hu hv) hu hv hc ht
  obtain ⟨i,hi⟩:=clip_scalar hk a b
  obtain ⟨j,hj⟩:=clip_scalar hk s t
  rw [shade_expand hk hd hu hv,hi,hj]
  exact tie_sub (tie_scale (hf s t)) (tie_scale (hf a b))

theorem cols_tied (hA:AxisPair A) (hK:AxisPair K) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (a b:k) :
    let J:=shade K A a b
    let C₀:=fun B => invariant U V (centerPoly A K D U V) (-4*V*B)
    C₀ (cs J) ∧ C₀ (ct J) ∧ C₀ (cu J) := by
  have hf:=shade_tied hA hK hk hd hu hv hc ht a b
  dsimp only [cs,ct,cu]
  simp only [mul_sub]
  exact ⟨tie_sub (hf ..) (hf ..),tie_sub (hf ..) (hf ..),
    tie_sub (tie_sub (hf ..) (hf ..)) (tie_sub (hf ..) (hf ..))⟩
end Aster71.Plane.Jet.Panel
end
end
section
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B R W C₀ Zeta:Four k}

def Law (A B R Zeta:Four k) := A*pderiv 0 Zeta=B*pderiv 1 Zeta+R*Zeta

theorem invariant_law (hi:invariant U V W (C₀*Zeta)) :
    Law (2*V*W*C₀) (U*W*C₀)
      (Tag.transport U V W*C₀-W*Tag.transport U V C₀) Zeta := by
  simp only [Law,invariant,Tag.transport,pderiv_mul] at *
  linear_combination hi

def grad (A B R:Four k) := A*pderiv 1 B+A*R-B*pderiv 1 A
def pulse (A R:Four k) := A*pderiv 1 R-R*pderiv 1 A

theorem Law.next (hg:Law A B R Zeta) :
    A^2*pderiv 0 (pderiv 1 Zeta) =
      A*B*pderiv 1 (pderiv 1 Zeta)+grad A B R*pderiv 1 Zeta+pulse A R*Zeta := by
  unfold Law at hg
  have hx:=congrArg (pderiv 1) hg
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul,pderiv_comm 1 0] at hx
  unfold grad pulse
  linear_combination A*hx - (pderiv 1 A)*hg

def speed (A B:Four k) := em B + MvPolynomial.X 1*em A

theorem second_embed {Zeta:Four k} :
    secondDrift (em Zeta)=em (pderiv 0 Zeta)+MvPolynomial.X 1 *em (pderiv 1 Zeta) := by
  rw [secondDrift,vv_embed,mul_zero,add_zero,dx_embed,vy_embed]

theorem Law.start (hg:Law A B R Zeta) :
    em A*secondDrift (em Zeta)= speed A B*em (pderiv 1 Zeta)+em R*em Zeta := by
  unfold Law at hg
  rw [second_embed,speed]
  have hx:=congrArg (em) hg
  simp only [map_mul,map_add] at hx
  linear_combination hx

theorem Law.gradual (hg:Law A B R Zeta) :
    (em A)^2*secondDrift (em (pderiv 1 Zeta))=
      em A * speed A B * em (pderiv 1 (pderiv 1 Zeta))+
      em (grad A B R)*em (pderiv 1 Zeta)+em (pulse A R)*em Zeta := by
  rw [second_embed,speed]
  have hx:=congrArg (em) hg.next
  simp only [map_mul,map_add,map_pow] at hx
  linear_combination hx

theorem forward_product (P Q:Poly k) :
    secondDrift (P*Q)=secondDrift P*Q+P*secondDrift Q := by
  rw [secondDrift,dx_product,pderiv_mul,pderiv_mul,secondDrift,secondDrift]
  ring

theorem forward_add (P Q:Poly k) :
    secondDrift (P+Q)=secondDrift P+secondDrift Q := by
  rw [secondDrift,dx_add,map_add,map_add,secondDrift,secondDrift]
  ring

def bend (A B R:Four k) := (em A)^2*secondDrift (speed A B)+ speed A B*em (grad A B R)+
  em A*(em R-secondDrift (em A))*speed A B
def incline (A B R:Four k) := (em A)^2*secondDrift (em R)+ speed A B*em (pulse A R)+
  em A*(em R-secondDrift (em A))*em R

theorem Law.last (hg:Law A B R Zeta) :
    (em A)^3*secondDrift (secondDrift (em Zeta))=
      em A*speed A B^2*em (pderiv 1 (pderiv 1 Zeta))+
      bend A B R*em (pderiv 1 Zeta)+incline A B R*em Zeta := by
  have he:=congrArg secondDrift (hg.start)
  rw [forward_product,forward_add,forward_product,forward_product] at he
  unfold bend incline
  linear_combination (em A)^2*he + speed A B*hg.gradual +
    em A*(em R-secondDrift (em A))*hg.start
end Aster71.Plane.Jet.Panel
end
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B R W C₀ Zeta:Four k}

def axisMinor (W Zeta:Four k) := W*pderiv 1 Zeta - Zeta*pderiv 1 W
def axisPanel (X₀ X₁ X₂:Four k) :=
  axisMinor X₁ X₂ * pderiv 1 (pderiv 1 X₀) +
  axisMinor X₂ X₀ * pderiv 1 (pderiv 1 X₁) +
  axisMinor X₀ X₁ * pderiv 1 (pderiv 1 X₂)

theorem Law.compare (hw:Law A B R W) (hz:Law A B R Zeta) :
    em A*minor (em W) (em Zeta)=speed A B * em (axisMinor W Zeta) := by
  rw [minor,axisMinor,map_sub,map_mul,map_mul]
  linear_combination em W * hz.start - em Zeta * hw.start

theorem Law.matrix (h₀:Law A B R W) (h₁:Law A B R C₀) (h₂:Law A B R Zeta) :
    (em A)^4*panel (em W) (em C₀) (em Zeta)=
      em A*speed A B^3 * em (axisPanel W C₀ Zeta) := by
  have pair (P Q J:Four k) (hp:Law A B R P) (hq:Law A B R Q) (hj:Law A B R J) :
      (em A)^4*(minor (em P) (em Q)*secondDrift (secondDrift (em J))) =
      speed A B*em (axisMinor P Q) *
        (em A*speed A B^2*em (pderiv 1 (pderiv 1 J))+
          bend A B R*em (pderiv 1 J)+incline A B R*em J) := by
    rw [←hp.compare hq,←hj.last]
    ring
  rw [panel,mul_add,mul_add,pair C₀ Zeta W h₁ h₂ h₀,pair Zeta W C₀ h₂ h₀ h₁,
    pair W C₀ Zeta h₀ h₁ h₂]
  simp only [axisPanel,axisMinor,map_mul,map_add,map_sub]
  ring

theorem axis_rank (h₀:Law A B R W) (h₁:Law A B R C₀) (h₂:Law A B R Zeta)
    (ha:A≠0) (hp:panel (em W) (em C₀) (em Zeta)≠0) :
    axisPanel W C₀ Zeta≠0 := by
  intro hz
  have hx:=h₀.matrix h₁ h₂
  rw [hz,map_zero,mul_zero] at hx
  have hn:em A≠0 := by
    intro he
    have hm:=Cramer.forward_embed A
    rw [he,map_zero] at hm
    exact ha (Polynomial.C_eq_zero.mp hm.symm)
  exact mul_ne_zero (pow_ne_zero _ hn) hp hx

theorem multiplicative_width {K:Four k} (hn:K*R≠0) (hl:Aster71.Plane.Cubic.Grid.Arc.Short (K*R)) : Aster71.Plane.Cubic.Grid.Arc.Short K := by
  have ht:K∣K*R:=dvd_mul_right ..
  exact ⟨(small_factor ht hn _).trans hl.1,(small_factor ht hn _).trans hl.2.1,
    (small_factor ht hn _).trans hl.2.2⟩

theorem rank_fixed {K:Four k} (hk:Pure K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hA:AxisPair A) (hK:AxisPair K) (hn:V≠0)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (a b:k) (hp:panel (colS (shade K A a b)) (colT (shade K A a b)) (colU (shade K A a b))≠0) :
    let J:=shade K A a b
    axisPanel (cs J) (ct J) (cu J) ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩:=cols_tied hA hK hk hd hu hv hc ht a b
  rw [colS_cs,colT_ct,colU_cu] at hp
  have ht₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Four k)≠0 := by
    rw [←map_ofNat C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr ht₂
  have h₄:-(4:Four k)*V≠0 := by
    rw [show (4:Four k)=2*2 by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h₂p h₂p)) hn
  have hp₀:centerPoly A K D U V≠0 := by
    intro he
    have hw (s t:k):clip s t (shade K A a b)=0 := by
      apply mul_left_cancel₀ h₄
      rw [shade_expand hk hd hu hv,he,clip,clip]
      simp [clip]
    apply hp
    rw [cs,hw,hw,sub_self,map_zero]
    have hdx:dx (0:Poly k)=0:=by apply MvPolynomial.ext;intro i;simp [coeff_dx]
    have hz : secondDrift (0:Poly k)=0 := by simp [secondDrift,hdx]
    simp only [panel,minor,hz,mul_zero,zero_mul,zero_sub,sub_zero,zero_add]
  exact axis_rank (invariant_law h₁) (invariant_law h₂) (invariant_law h₃)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂p hn) hp₀) h₄) hp

structure Ranked (F:Poly k) : Prop where
  form : ∃ (K J U G R:Four k) (a b:k), Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed G ∧ Fixed R ∧
    degreeOf 1 R=0 ∧ IsRelPrime U (G*R) ∧
    rate F 1=K*(G*J)*U ∧ rate F 2=K*(G*J)*(G*R) ∧
    Central U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R)) ∧
    LastAxis U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R)) ∧
    lift a b K≠0 ∧
    let Zeta:=shade K (rate F 0) a b
    axisPanel (cs Zeta) (ct Zeta) (cu Zeta) ≠0

theorem scene_ranked {H:Poly k} (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (hd:weightedTotalDegree total G≤13)
    (hf:Original Γ g H) (hs:DoubleShape F) : Ranked F := by
  obtain ⟨K,J,U,M,L,hk,hj,hu,hm,hl,h₀,h₁,h₂,h₃,ht,hc⟩:=hs.form
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (lt_of_lt_of_le Dp h.count)
  have hn:=top_live h hz
  have hw:=witnessed_scene h p hh hd hf
  have hD:=hm.mul hj
  have hV:=hm.mul hl
  have hB:rate F 1=K*(M*J*U):=h₂.trans (mul_assoc ..)
  have hC:rate F 2=K*(M*J*(M*L)):=h₃.trans (mul_assoc ..)
  have hb:K*(M*J*(M*L))≠0 := hC ▸ h.rate_ne
  have he:Aster71.Plane.Cubic.Grid.Arc.Short (K*(M*J*(M*L))) := hC ▸ h.bounds.short 2
  have hg:=rank_top h hw hk (hD.mul hu) (hD.mul hV) hB hC (S z) (T z) hn
  refine ⟨K,J,U,M,L,S z,T z,hk,hj,hu,hm,hl,h₀,h₁,h₂,h₃,hc,ht,?_,?_⟩
  · rw [hC,lift,clip_mul,map_mul] at hn
    exact left_ne_zero_of_mul hn
  · exact rank_fixed hk hD hu hV (h.bounds.short 0).2 (multiplicative_width hb he).2
      (right_ne_zero_of_mul (right_ne_zero_of_mul hb)) hc ht _ _ hg
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B R W C₀ Zeta:Four k}

def eastMinor (W Zeta:Four k) := W*pderiv 0 Zeta-Zeta*pderiv 0 W
def east (X₀ X₁ X₂:Four k) :=
  eastMinor X₁ X₂ * pderiv 0 (pderiv 0 X₀) +
  eastMinor X₂ X₀ * pderiv 0 (pderiv 0 X₁) +
  eastMinor X₀ X₁ * pderiv 0 (pderiv 0 X₂)

def down (A B R:Four k) := A^2*pderiv 0 B+B*grad A B R+A*(R-pderiv 0 A)*B
def side (A B R:Four k) := A^2*pderiv 0 R+B*pulse A R+A*(R-pderiv 0 A)*R

theorem Law.last₀ (h:Law A B R Zeta) :
    A^3*pderiv 0 (pderiv 0 Zeta)=
      A*B^2*pderiv 1 (pderiv 1 Zeta)+down A B R*pderiv 1 Zeta+side A B R*Zeta := by
  have hx:=h.next
  unfold Law at h
  have he:=congrArg (pderiv 0) h
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul] at he
  unfold down side
  linear_combination A^2*he+B*hx+A*(R-pderiv 0 A)*h

theorem Law.compare₀ (hw:Law A B R W) (hz:Law A B R Zeta) :
    A*eastMinor W Zeta=B*axisMinor W Zeta := by
  unfold Law at *
  unfold eastMinor axisMinor
  linear_combination W*hz-Zeta*hw

theorem Law.matrix₀ (h₀:Law A B R W) (h₁:Law A B R C₀) (h₂:Law A B R Zeta) :
    A^4*east W C₀ Zeta=A*B^3*axisPanel W C₀ Zeta := by
  have pair (P Q J:Four k) (hp:Law A B R P) (hq:Law A B R Q) (hj:Law A B R J) :
      A^4*(eastMinor P Q*pderiv 0 (pderiv 0 J)) =
      B*axisMinor P Q*(A*B^2*pderiv 1 (pderiv 1 J)+
        down A B R*pderiv 1 J+side A B R*J) := by
    rw [←hp.compare₀ hq,←hj.last₀]
    ring
  rw [east,mul_add,mul_add,pair C₀ Zeta W h₁ h₂ h₀,pair Zeta W C₀ h₂ h₀ h₁,
    pair W C₀ Zeta h₀ h₁ h₂]
  unfold axisPanel axisMinor
  ring

theorem three_intertwine (hv:V≠0) (ha:A≠0) (hb:B≠0)
    (h₀:invariant U V A (B*W)) (h₁:invariant U V A (B*C₀))
    (h₂:invariant U V A (B*Zeta)) :
    (2*V)^3*east W C₀ Zeta = U^3*axisPanel W C₀ Zeta := by
  have ht₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Four k)≠0 := by
    rw [←map_ofNat C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr ht₂
  have h:= (invariant_law h₀).matrix₀ (invariant_law h₁) (invariant_law h₂)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₂p hv) (pow_ne_zero 4 (mul_ne_zero ha hb)))
  linear_combination h

theorem content (hc:IsRelPrime U V)
    (he:(2*V)^3*east W C₀ Zeta = U^3*axisPanel W C₀ Zeta) :
    V^3∣axisPanel W C₀ Zeta := by
  have hm:V^3∣U^3*axisPanel W C₀ Zeta := by
    rw [←he,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact (hc.symm.pow ..).dvd_of_dvd_mul_left hm
end Aster71.Plane.Jet.Panel
end
end
set_option maxRecDepth 15000
section
set_option maxHeartbeats 1400000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B R W C₀ Zeta:Four k}
def strip (d:ℕ) (Zeta:Four k) := MvPolynomial.X 1*pderiv 1 Zeta - (d:Four k)*Zeta

theorem strip_bound (h:degreeOf 1 Zeta≤d) : degreeOf 1 (strip d Zeta)≤d-1 := by
  unfold strip
  rw [Zeta.as_sum,map_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun u hu => ?_
  have hm: u 1≤d:=(monomial_le_degreeOf _ hu).trans h
  rw [MvPolynomial.X_mul_pderiv_monomial,nsmul_eq_mul]
  by_cases he:u 1=d
  · simp [he]
  rw [←sub_mul]
  refine (degreeOf_mul_le ..).trans ?_
  have hz:degreeOf 1 ((u 1:Four k)-(d:Four k))=0 := by
    rw [←map_natCast C,←map_natCast C,←map_sub,degreeOf_C]
  rw [hz,zero_add,degreeOf_monomial_eq _ _ (mem_support_iff.mp hu)]
  omega

def strip₂ (d:ℕ) (Zeta:Four k) := strip (d-1) (strip d Zeta)
def stripMinor (d:ℕ) (A B:Four k) := A*strip d B-B*strip d A
def stripPanel (d:ℕ) (A B Zeta:Four k) := stripMinor d B Zeta * strip₂ d A +
  stripMinor d Zeta A * strip₂ d B + stripMinor d A B * strip₂ d Zeta

theorem strip_expand (d:ℕ) (A B Zeta:Four k) :
    stripPanel d A B Zeta=MvPolynomial.X 1^3*axisPanel A B Zeta := by
  unfold stripPanel stripMinor strip₂ strip axisPanel axisMinor
  have hp (n:ℕ) : pderiv 1 (n:Four k)=0 := by rw [←map_natCast C,pderiv_C]
  simp only [map_sub,pderiv_mul,pderiv_X_self,hp]
  ring

theorem strip_cost (ha:degreeOf 1 A≤d) (hb:degreeOf 1 B≤d) (hc:degreeOf 1 Zeta≤d) :
    degreeOf 1 (stripMinor d B Zeta*strip₂ d A)≤d+(d-1)+(d-2) := by
  have ha' : degreeOf 1 (strip₂ d A)≤d-2 := strip_bound (Aster71.Plane.Jet.Panel.strip_bound ha)
  exact (degreeOf_mul_le ..).trans (Nat.add_le_add
    ((degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add hb (Aster71.Plane.Jet.Panel.strip_bound hc)))
      ((degreeOf_mul_le ..).trans (Nat.add_le_add hc (Aster71.Plane.Jet.Panel.strip_bound hb))))) ha')

theorem panel_bound (ha:degreeOf 1 A≤d) (hb:degreeOf 1 B≤d) (hc:degreeOf 1 Zeta≤d)
    (hn:axisPanel A B Zeta≠0) :
    degreeOf 1 (axisPanel A B Zeta)+6 ≤ 3*d := by
  have he:degreeOf 1 (stripPanel d A B Zeta)≤d+(d-1)+(d-2) :=
    (degreeOf_add_le ..).trans (max_le
      ((degreeOf_add_le ..).trans (max_le (strip_cost ha hb hc) (strip_cost hb hc ha)))
      (strip_cost hc ha hb))
  rw [strip_expand,degreeOf_mul_eq (pow_ne_zero 3 (X_ne_zero _)) hn,
    X_pow_eq_monomial,degreeOf_monomial_eq _ _ one_ne_zero,Finsupp.single_eq_same] at he
  omega
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1400000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}


namespace Panel
variable {A B R W:Four k} {s t:k}

theorem clip_y (h:degreeOf 1 Zeta≤d) (s t:k) : degreeOf 1 (clip s t Zeta)≤d :=
  (clip_limit Zeta s t).2.2.trans h

theorem shade_y (h:degreeOf 1 A≤d) (hk:Pure K) (s t:k) :
    degreeOf 1 (shade K A s t)≤d := by
  exact (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add (clip_y hk.2.le ..) h).trans (by omega)))
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add hk.2.le (clip_y h ..)).trans (by omega))))

theorem cols_degree (h:degreeOf 1 Zeta≤d) :
    degreeOf 1 (cs Zeta)≤d ∧ degreeOf 1 (ct Zeta)≤d ∧ degreeOf 1 (cu Zeta)≤d := by
  have h₀ (a b c e:k) : degreeOf 1 (clip a b Zeta-clip c e Zeta)≤d :=
    (degreeOf_sub_le ..).trans (max_le (clip_y h ..) (clip_y h ..))
  exact ⟨h₀ ..,h₀ ..,(degreeOf_sub_le ..).trans (max_le (h₀ ..) (h₀ ..))⟩

theorem center_nonzero (hk:Pure K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hn:V≠0) (hp:axisPanel (cs (shade K A s t)) (ct (shade K A s t)) (cu (shade K A s t))≠0) :
    centerPoly A K D U V≠0 := by
  have ht₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Four k)≠0 := by
    rw [←map_ofNat C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr ht₂
  have h₄:-(4:Four k)*V≠0 := by
    rw [show (4:Four k)=2*2 by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h₂p h₂p)) hn
  intro he
  have hw (a b:k):clip a b (shade K A s t)=0 := by
    apply mul_left_cancel₀ h₄
    rw [shade_expand hk hd hu hv,he]
    simp [clip]
  apply hp
  simp [axisPanel,axisMinor,cs,hw]

theorem factor (hA:AxisPair A) (hK:AxisPair K) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hn:V≠0)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    (hr:IsRelPrime U V)
    (hp:axisPanel (cs (shade K A s t)) (ct (shade K A s t)) (cu (shade K A s t))≠0) :
    let Zeta:=shade K A s t
    ∃ J:Four k, J≠0 ∧ axisPanel (cs Zeta) (ct Zeta) (cu Zeta)=V^3*J ∧
      degreeOf 1 J+3*degreeOf 1 V+6≤3*degreeOf 1 A := by
  obtain ⟨h₀,h₁,h₂⟩:=cols_tied hA hK hk hd hu hv hc ht s t
  have ha:=center_nonzero hk hd hu hv hn hp
  have h₄:-(4:Four k)*V≠0 := by
    have he:(4:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 4).mp Dp
    apply mul_ne_zero _ hn
    rw [neg_ne_zero,←map_ofNat C 4]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr he
  obtain ⟨J,hJ⟩:=content hr (three_intertwine hn ha h₄ h₀ h₁ h₂)
  have hj:J≠0:=by intro hz;rw [hJ,hz,mul_zero] at hp;exact hp rfl
  refine ⟨J,hj,hJ,?_⟩
  obtain ⟨hs₀,ht₀,hu₀⟩:=cols_degree (shade_y (le_refl _) hk s t (A:=A))
  have hg:=panel_bound hs₀ ht₀ hu₀ hp
  rw [hJ,degreeOf_mul_eq (pow_ne_zero 3 hn) hj,pow_succ V 2,pow_two,
    degreeOf_mul_eq (mul_ne_zero hn hn) hn,degreeOf_mul_eq hn hn] at hg
  omega
end Aster71.Plane.Jet.Panel
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}

def pulse (d m:ℕ) := first_fee 3 m+first_fee d m

theorem pulse_anti {d j:ℕ} (h:j ≤ d) : pulse d m ≤ pulse j m := by
  unfold pulse first_fee
  split_ifs <;> omega

theorem pulse_gain {j:ℕ} : pulse 0 m ≤ pulse j m+j := by
  unfold pulse first_fee
  split_ifs <;> omega

theorem shift_total {d:ℕ} (hd:P.natDegree=d)
    (ht:∀j,(«X»-C α)^(pulse j m)∣(taylor (C r) P).coeff j) :
    C ((«X»-C α)^(pulse d m))∣P := by
  have hh : C ((«X»-C α)^(pulse d m))∣taylor (C r) P := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj:j ≤ d
    · exact (pow_dvd_pow _ (pulse_anti hj)).trans (ht j)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,hd];omega)]
    exact dvd_zero _
  obtain ⟨V,hV⟩ := hh
  refine ⟨taylor (-C r) V,?_⟩
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C]
    using congrArg (taylor (-C r)) hV

theorem pulse_hit (hg:g.eval α=r)
    (ht:∀j,(«X»-C α)^(pulse j m)∣(taylor (C r) P).coeff j) :
    («X»-C α)^(pulse 0 m)∣P.eval g := by
  have he : P.eval g=(taylor (C r) P).eval (g-C r) := by
    rw [taylor_eval]
    simp
  have h : «X»-C α∣g-C r := dvd_iff_isRoot.mpr (by simp [IsRoot,hg])
  rw [he,eval_eq_sum]
  apply Finset.dvd_sum
  intro j _
  have hh:=mul_dvd_mul (ht j) (pow_dvd_pow_of_dvd h j)
  rw [←pow_add] at hh
  exact (pow_dvd_pow _ pulse_gain).trans hh
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
variable (s:Slice I site val μ H P Q U Γ J «Y»)
include s

theorem Slice.loc {i:κ} (hi:i∈I) (j:ℕ) :
    («X»-C (site i))^(pulse j (μ i))∣(taylor (C (val i)) (gap P Q)).coeff j := by
  have hh := s.p.local_cross s.q hi 3 j
  rw [crossAt,shift_top s.p.deg,shift_top s.q.deg] at hh
  rw [gap,map_sub,taylor_mul,taylor_mul,taylor_C,taylor_C,coeff_sub,coeff_C_mul,coeff_C_mul]
  exact hh

theorem Slice.cap : weighted (gap P Q) 132162 (2*H-5*132162) := by
  intro j hj
  have h:=le_trans (le_natDegree_of_ne_zero hj) s.le
  have he:=s.p.high s.q (by decide : 3 ≤ 3) (by omega : j ≤ 3)
  rw [coeff_gap]
  apply Nat.le_sub_of_add_le
  refine le_trans (le_of_eq ?_) he
  ring


end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}


def levy (I:Finset κ) (site:κ→K) (μ:κ→ℕ) :=
  ∏i∈I,(«X»-C (site i))^(μ i)

theorem levy_ne : levy I site μ≠0 := Finset.prod_ne_zero_iff.mpr
  fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _)

theorem levy_deg : (levy I site μ).natDegree = ∑i∈I,μ i := by
  rw [levy,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

theorem levy_dvd (hs:Set.InjOn site ↑I) (h:∀i∈I,C ((«X»-C (site i))^(μ i))∣P) :
    C (levy I site μ)∣P := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  refine Finset.prod_dvd_of_coprime ?_ (fun i hi=>by have ha:=h i hi;rw [C_dvd_iff_dvd_coeff] at ha;exact ha n)
  intro i hi j hj hne
  have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K))
    (show site i ≠ site j from fun e => hne (hs hi hj e))
  exact hu.pow

theorem levy_sep (hs:Set.InjOn site ↑I) {i:κ} (hi:i∈I) :
    ∃ f,levy I site μ=(«X»-C (site i))^(μ i)*f ∧ f.eval (site i)≠0 := by
  refine ⟨levy (I.erase i) site μ,(mul_prod_erase _ _ hi).symm,?_⟩
  rw [levy,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have ht:site i≠site j := fun e=>(mem_erase.mp hj).1 (hs hi (mem_erase.mp hj).2 e).symm
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr ht)

theorem levy_cancel (hs:Set.InjOn site ↑I) {i:κ} (hi:i∈I)
    (hh:(«X»-C (site i))^m ∣ levy I site μ*g) :
    («X»-C (site i))^(m-μ i)∣g := by
  by_cases hx:m ≤ μ i
  · rw [Nat.sub_eq_zero_of_le hx,pow_zero];exact one_dvd _
  obtain ⟨f,hf,hn⟩ := levy_sep (μ:=μ) hs hi
  have hr:IsRelPrime («X»-C (site i)) f :=
    (prime_X_sub_C (site i)).irreducible.isRelPrime_iff_not_dvd.mpr
      (fun h=>hn (dvd_iff_isRoot.mp h))
  have hh':(«X»-C (site i))^(μ i)*(«X»-C (site i))^(m-μ i)∣
      («X»-C (site i))^(μ i)*(f*g) := by
    rw [←pow_add,show μ i+(m-μ i)=m by omega,←mul_assoc,←hf]
    exact hh
  exact hr.pow_left.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))).mp hh')


end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

variable {D:K[X][X]} {d ρ:ℕ}
structure Trimmed (I:Finset κ) (site:κ→K) (μ:κ→ℕ) (H d ρ:ℕ) (P Q D:K[X][X]) : Prop where
  eq : gap P Q=C (levy I site (fun i=>pulse d (μ i)))*D
  ne : D≠0
  deg : D.natDegree=d
  high : (5+d)*132162+ρ+(∑i∈I,pulse d (μ i)) ≤ 2*H
  wt : weighted D 132162 (d*132162+ρ)

theorem Trimmed.transfer (t:Trimmed I site μ H d ρ P Q D)
    (hg:Irreducible G) (hd:0<G.natDegree) (he:G∣gap P Q) : G∣D := by
  rw [t.eq] at he
  refine (hg.prime.dvd_or_dvd he).resolve_left ?_
  intro hh
  have hz:=natDegree_le_of_dvd hh (C_ne_zero.mpr levy_ne)
  rw [natDegree_C] at hz
  omega
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
variable (s:Slice I site val μ H P Q U Γ J «Y»)
include s

theorem Slice.extract (hd:(gap P Q).natDegree=d) :
    ∃D:K[X][X],∃ρ:ℕ,Trimmed I site μ H d ρ P Q D := by
  let u:=fun i=>pulse d (μ i)
  let «Z»:=levy I site u
  obtain ⟨D,hD⟩ := levy_dvd (μ:=u) s.hs (fun i hi=>shift_total (r:=val i) hd (m:=μ i) (s.loc hi))
  have hn:D≠0 := right_ne_zero_of_mul (hD ▸ s.ne : C «Z»*D ≠ 0)
  have hz:«Z»≠0 := levy_ne
  have hd':D.natDegree=d := by rw [hD,natDegree_C_mul hz] at hd;exact hd
  have hw : ∀j, D.coeff j≠0 → (D.coeff j).natDegree+j*132162+«Z».natDegree+5*132162 ≤ 2*H := by
    intro j hj
    have hm : (gap P Q).coeff j≠0 := by rw [hD,coeff_C_mul];exact mul_ne_zero hz hj
    have hl := s.full.low
    have he := s.cap j hm
    rw [hD,coeff_C_mul,natDegree_mul hz hj] at he
    omega
  have ht : D.coeff d≠0 := by rw [←hd',coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
  have htop:=hw d ht
  let v:=2*H-«Z».natDegree-5*132162-d*132162
  refine ⟨D,v,hD,hn,hd',?_,?_⟩
  · rw [Nat.add_mul]
    change _ + v + ∑i∈I,u i ≤ _
    rw [←levy_deg (site:=site)]
    change _ + v + «Z».natDegree ≤ _
    unfold v
    omega
  intro j hj
  have := hw j hj
  unfold v
  omega


end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}


variable {n:ℕ}

def guide (G:K[X][X]) (n:ℕ) := hasseDeriv n G

theorem guide_expr (hd:G.natDegree=n+1) :
    guide G n=C (G.coeff n)+C ((n+1:ℕ) * G.coeff (n+1))*«X» := by
  apply Polynomial.ext
  intro i
  rw [guide,hasseDeriv_coeff,coeff_add]
  match i with
  | 0 => simp
  | 1 => simp [Nat.add_comm 1 n,Nat.choose_succ_self_right]
  | i+2 =>
    rw [coeff_eq_zero_of_natDegree_lt (p:=G) (by omega : G.natDegree < i+2+n)]
    rw [coeff_C_mul,coeff_X,coeff_C];simp

theorem guide_ne (hd:G.natDegree=n+1) (hc:((n+1:ℕ):K)≠0) : guide G n ≠0 := by
  intro hh
  have hv:G.coeff (n+1)≠0 := by
    rw [←hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hd;omega)
  have he := congrArg (fun p:K[X][X]=>p.coeff 1) hh
  rw [guide_expr hd] at he
  simp only [coeff_add,coeff_C,one_ne_zero,ite_false,coeff_C_mul,coeff_X_one,mul_one,zero_add,
    coeff_zero] at he
  exact mul_ne_zero (by rw [←map_natCast (C : K→+*K[X])];exact C_ne_zero.mpr hc) hv he

theorem guide_degree (hd:G.natDegree=n+1) : (guide G n).natDegree ≤ 1 := by
  rw [guide_expr hd]
  exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by rw [natDegree_C,natDegree_X])))

theorem guide_bound {D:K[X][X]} {d:ℕ} (hD:D≠0) (hdd:D.natDegree=d)
    (hw:weighted D N (d*N+H)) (hh:G∣D) (hd:G.natDegree=n+1)
    (hg:g.natDegree ≤ N) : ((guide G n).eval g).natDegree ≤ N+H := by
  obtain ⟨E,he⟩:=hh
  have hn:=he ▸ hD
  have hnG:G≠0:=left_ne_zero_of_mul hn
  have hnE:E≠0:=right_ne_zero_of_mul hn
  rw [he,natDegree_mul hnG hnE,hd] at hdd
  rw [he,←crest_weighted_iff,crest_mul hnG hnE,←hdd,Nat.add_mul,Nat.succ_mul] at hw
  have hf:=crest_floor (N:=N) hnE
  have ht:weighted G N (n*N+(N+H)) := crest_weighted_iff.mp (by omega)
  apply weighted_eval _ hg
  intro i hi
  rw [guide,hasseDeriv_coeff] at hi ⊢
  have hx:=ht (i+n) (right_ne_zero_of_mul hi)
  rw [Nat.add_mul] at hx
  refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
  rw [←map_natCast (C:K→+*K[X]),natDegree_C]
  omega

end Aster71.Plane.Cramer.Pentagon
end
end
section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

variable {n d:ℕ}

theorem mono_low {W:K[X]} (hh:W∣«X»^d) (hu:W.coeff (n+1)≠0) :
    W.coeff n = 0 := by
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow prime_X d).mp hh
  have hl:=natDegree_le_of_dvd hi.dvd (pow_ne_zero _ X_ne_zero)
  rw [natDegree_X_pow] at hl
  exact X_pow_dvd_iff.mp hi.symm.dvd n (by have:=le_natDegree_of_ne_zero hu;omega)

theorem mono_dvd {W:K[X]} (hd:W.natDegree ≤ d)
    (hu:W.coeff d≠0) (hl:∀j<d,W.coeff j=0) : W∣«X»^d := by
  have h : W=C (W.coeff d)*«X»^d := by
    ext j
    rw [coeff_C_mul,coeff_X_pow]
    rcases lt_trichotomy j d with hj|hj|hj
    · simp [hl j hj,hj.ne,hj.ne']
    · simp [hj]
    simp [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),hj.ne,hj.ne']
  rw [h]
  simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu))) (dvd_refl ((«X»:K[X])^d))

theorem tap (hp:P.natDegree=d) (hG:G∣P) (hd:G.natDegree=n+1)
    (hr:g.eval α=r)
    (hu:(P.coeff d).eval α≠0)
    (hl:∀j<d, «X»-C α∣(taylor (C r) P).coeff j) :
    «X»-C α∣(guide G n).eval g := by
  let f:=evalRingHom α
  let h:=fun P:K[X][X] => (taylor (C r) P).map f
  have hh:h G∣h P := by
    obtain ⟨A,hA⟩ := hG
    exact ⟨h A,by rw [hA];simp [h,taylor_mul]⟩
  have hu':(h P).coeff d≠0 := by
    unfold h
    rw [coeff_map,←hp,coeff_taylor_natDegree]
    rw [←hp,coeff_natDegree] at hu
    exact hu
  have hm:h P∣«X»^d := by
    apply mono_dvd ((natDegree_map_le ..).trans (by rw [natDegree_taylor,hp])) hu'
    intro j hj
    rw [coeff_map]
    exact dvd_iff_isRoot.mp (hl j hj)
  have hhg:(h G).coeff (n+1)≠0 := by
    unfold h
    rw [coeff_map,←hd,coeff_taylor_natDegree]
    rw [←hp,coeff_natDegree] at hu
    obtain ⟨A,hA⟩:=hG
    rw [hA,leadingCoeff_mul,eval_mul] at hu
    exact left_ne_zero_of_mul hu
  have hz:=mono_low (hh.trans hm) hhg
  unfold h at hz
  rw [coeff_map,taylor_coeff] at hz
  apply dvd_iff_isRoot.mpr
  change eval α ((guide G n).eval g)=0
  change f ((hasseDeriv n G).eval g)=0
  change f ((hasseDeriv n G).eval (C r))=0 at hz
  rw [←eval₂_at_apply] at hz ⊢
  have hh:f g=f (C r) := hr.trans (by simp [f])
  rwa [hh]


end Aster71.Plane.Cramer.Pentagon
end
end
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Pentagon
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {P Q U V G:K[X][X]}
    {I : Finset κ} {site val : κ→K} {μ:κ→ℕ} {H m N:ℕ}
    {α r:K} {g β γ:K[X]}

variable {D:K[X][X]} {d ρ:ℕ}
open Directions Lens
variable {Γ:Finset ι} {J:ι→Finset κ} {«Y»:ι→K[X]}
variable (s:Slice I site val μ H P Q U Γ J «Y») (t:Trimmed I site μ H d ρ P Q D)
include s t

theorem Slice.collect (z:ι) (hz:z∈Γ) (hn:D.eval («Y» z)≠0) :
    (∑i∈J z,(first_fee 0 (μ i)-first_fee d (μ i)))  ≤  d*132162+ρ := by
  have hs := s.full.sub z hz
  refine sum_fees (s.hs.mono hs) hn (weighted_eval t.wt (s.degree z hz)) ?_
  intro i hi
  have hh:=pulse_hit (s.hit z hz i hi) (s.loc (hs hi))
  rw [t.eq,eval_mul,eval_C] at hh
  have hr:=levy_cancel s.hs (hs hi) hh
  rw [pulse,pulse,Nat.add_sub_add_left] at hr
  exact hr

theorem Slice.reserve {i:κ} (hi:i∈I) (j:ℕ) :
    («X»-C (site i))^(pulse j (μ i)-pulse d (μ i))∣(taylor (C (val i)) D).coeff j := by
  have hh:=s.loc hi j
  rw [t.eq,taylor_mul,taylor_C,coeff_C_mul] at hh
  have hx := levy_cancel (m:=pulse j (μ i)) (μ:=fun i=>pulse d (μ i)) s.hs hi hh
  exact hx

theorem Slice.linear_high (hd:d=1) (z:ι) (hz:z∈Γ) (hn:D.eval («Y» z)≠0) :
    ((J z).filter fun i=>3 ≤ μ i).card  ≤  132162+ρ := by
  subst d
  have he:=s.collect t z hz hn
  rw [one_mul] at he
  refine le_trans ?_ he
  rw [show ((J z).filter fun i=>3 ≤ μ i).card = ∑i∈J z,(if 3 ≤ μ i then 1 else 0) by rw [←sum_filter];simp]
  apply sum_le_sum
  intro i hi
  simp only [first_fee]
  split_ifs <;> omega


end Aster71.Plane.Cramer.Pentagon
end
