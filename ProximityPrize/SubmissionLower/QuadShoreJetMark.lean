import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
import ProximityPrize.SubmissionLower.QuadShoreJetBands
import Mathlib.LinearAlgebra.Vandermonde
import ProximityPrize.SubmissionLower.QuadLoomFiveEarnings
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadShoreJetMotive
import ProximityPrize.SubmissionLower.QuadCoalGlide
import ProximityPrize.SubmissionLower.QuadLoomFluxSevenOdd
import ProximityPrize.SubmissionLower.QuadTensorAmberRate
import ProximityPrize.SubmissionLower.QuadChannelPure
import Mathlib.RingTheory.Radical.Basic
import ProximityPrize.SubmissionLower.QuadRecastSource
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Jet
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube
variable {Z₁:Four k} {n:ℕ}

theorem end_tag (a r:k) (J:Four k) :
    pderiv 3 (ct a r (em J))=ct a r (em (pderiv 3 J)) := by
  induction J using MvPolynomial.induction_on with
  | C c=>simp [Cramer.tube,Cramer.embed]
  | add P Q hp hq=>simp only [map_add,hp,hq]
  | mul_X P i hp =>
    have hh:pderiv 3 (ct a r (em (MvPolynomial.X i)))=
        ct a r (em (pderiv 3 (MvPolynomial.X i))) := by
      fin_cases i <;> simp [Cramer.tube,Cramer.embed,pderiv_X,Pi.single_apply,pderiv_mul,pderiv_pow]
    simp only [map_mul,pderiv_mul,hp,hh,map_add]

theorem cross_together (hj:tick a^p∣ct a r (em J)) (hk:tick a^p∣ct a r (em L)) :
    tick a^(2*p)∣ct a r (cross J L) := by
  have h₁:=mul_dvd_mul hj (time_load hk)
  have h₂:=mul_dvd_mul hk (time_load hj)
  apply (mul_dvd_mul_iff_left (tick_ne a)).mp
  rw [←pow_succ',show 2*p+1=p+(p+1) by omega,pow_add]
  convert dvd_sub h₁ h₂ using 1
  rw [cross_drift,map_sub,map_mul,map_mul]
  ring

theorem touch_recover {A B:Aster71.Plane.Cramer.Poly k} (ha:Touch a r A n)
    (hb:tick a^m∣ct a r (A*B)) : tick a^(m-n)∣ct a r B := by
  by_cases hy:n< m
  swap
  · simp [Nat.sub_eq_zero_of_le (by omega : m≤n)]
  have hp:Prime (tick a):=(prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  obtain ⟨R,hR⟩:=ha.low
  have hn:¬tick a∣R:=by
    intro hz;apply ha.top;rw [hR,pow_succ];exact mul_dvd_mul_left _ hz
  have hd:tick a^n*tick a^(m-n)∣ct a r (A*B):=by rwa [←pow_add,Nat.add_sub_of_le hy.le]
  rw [map_mul,hR,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hd
  exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left hd

theorem cross_free (hv:em V≠0) (h:invariant U V J L) (hw:axisMinor J L=V*Z₁) :
    lin (em U) (em V)*em Z₁=2*cross J L := by
  have hx:=cross_move h
  rw [hw,map_mul] at hx
  apply mul_left_cancel₀ hv
  linear_combination -hx

theorem cross_cost (hv:em V≠0) (h:invariant U V J L) (hw:axisMinor J L=V*Z₁)
    (ha:Touch a r (lin (em U) (em V)) n)
    (hj:tick a^p∣ct a r (em J)) (hk:tick a^p∣ct a r (em L)) :
    tick a^(2*p-n)∣ct a r (em Z₁) := by
  apply touch_recover ha
  rw [cross_free hv h hw,map_mul]
  exact dvd_mul_of_dvd_right (cross_together hj hk) _

theorem stem_cost (hv:em V≠0) (h:invariant U V J (pderiv 3 J)) (hw:stem J=V*Z₁)
    (ha:Touch a r (lin (em U) (em V)) n) (hj:tick a^p∣ct a r (em J)) :
    tick a^(2*p-n)∣ct a r (em Z₁) := by
  refine cross_cost hv h hw ha hj ?_
  rw [←end_tag]
  exact tick_dvd hj 3

end Radius
end
section
namespace Panel
variable {A B R W C₀ Z₀:Four k}

theorem Law.minor (hw:Law A B R W) (hz:Law A B R Z₀) :
    Law (A^2) (A*B) (A*R+grad A B R) (axisMinor W Z₀) := by
  have hw':=hw.next
  have hz':=hz.next
  simp only [Law,axisMinor,map_sub,pderiv_mul] at hw hz ⊢
  linear_combination W*hz' - Z₀*hw'+A*pderiv 1 Z₀*hw-A*pderiv 1 W*hz

theorem invariant_column (h:invariant U V W Z₀) :
    Law (2*V*W) (U*W) (Tag.transport U V W) Z₀ := by
  unfold Law
  unfold invariant Tag.transport at h
  unfold Tag.transport
  linear_combination h

theorem axis_links (hv:V≠0) (hw:W≠0) (ha:invariant U V W A) (hb:invariant U V W B) :
    invariant U V (axisMinor W A) (axisMinor W B) := by
  have h₀:invariant U V W W:=mul_comm ..
  have hp:=(invariant_column h₀).minor (invariant_column ha)
  have hq:=(invariant_column h₀).minor (invariant_column hb)
  have he:=(hp.compare₀ hq)
  have ht₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Four k)≠0 := by
    rw [←map_ofNat C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr ht₂
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₂p hv) (pow_ne_zero 2 hw))
  simp only [invariant,Tag.transport] at *
  unfold eastMinor at he
  simp only [axisMinor] at he ⊢
  linear_combination he

theorem nested (A B W : Four k) :
    axisMinor (axisMinor W A) (axisMinor W B)=W*axisPanel W A B := by
  simp only [axisPanel,axisMinor,map_sub,pderiv_mul]
  ring

theorem axis_nested {P₁ P₂:Four k}
    (hv:V≠0) (h₁:axisMinor W A=V*P₁) (h₂:axisMinor W B=V*P₂)
    (h₃:axisPanel W A B=V^3*Z₀) :
    axisMinor P₁ P₂=V*(W*Z₀) := by
  have hh:=nested A B W
  rw [h₁,h₂,h₃] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  simp only [axisMinor,pderiv_mul] at hh ⊢
  linear_combination hh

end Panel
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube
variable {Z₁:Four k} {n:ℕ}
variable {A₁ B₁ C₁:Four k}
theorem panel_cost (hv:V≠0) (hr:IsRelPrime U V) (hw:A₁≠0)
    (ha:invariant U V A₁ B₁) (hb:invariant U V A₁ C₁) (hs:axisPanel A₁ B₁ C₁=V^3*Z₁)
    (hl:Touch a r (lin (em U) (em V)) n) (hp:Touch a r (em A₁) p)
    (hq:tick a^p∣ct a r (em B₁)) (ht:tick a^p∣ct a r (em C₁)) :
    tick a^(3*(p-n))∣ct a r (em Z₁) := by
  obtain ⟨M₁,hm⟩:=axis_content hr ha
  obtain ⟨M₂,hm'⟩:=axis_content hr hb
  have hi:=axis_links hv hw ha hb
  rw [hm,hm'] at hi
  have hv':em V≠0 := by
    intro he
    have hh:=Cramer.forward_embed V
    rw [he,map_zero] at hh
    exact hv (Polynomial.C_eq_zero.mp hh.symm)
  have h₁:=cross_cost hv' ha hm hl hp.low hq
  have h₂:=cross_cost hv' hb hm' hl hp.low ht
  have h₃:=cross_cost hv' (remove_both hv hi) (axis_nested hv hm hm' hs) hl h₁ h₂
  rw [map_mul (em)] at h₃
  exact (pow_dvd_pow _ (by omega)).trans (touch_recover hp h₃)


end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
local notation "δ" => pderiv (1:Fin 4)
variable {N H L n m:ℕ}

def Price (N c h:ℕ) (A:Four k):Prop:= A≠0→Cramer.altitude N (em A)+c≤h

theorem price_self (A:Four k) (N:ℕ) : Price N 0 (Cramer.altitude N (em A)) A :=
  fun _=>le_rfl

theorem Price.mul (ha:Price N n H A) (hb:Price N m L B) :
    Price N (n+m) (H+L) (A*B) := by
  intro hn
  specialize ha (left_ne_zero_of_mul hn)
  specialize hb (right_ne_zero_of_mul hn)
  rw [map_mul]
  have:=alt_mul (em A) (em B) N
  omega

theorem Price.sub (ha:Price N n H A) (hb:Price N n H B) :
    Price N n H (A-B) := by
  intro hn
  by_cases hA:A=0
  · have hB:B≠0:=fun h=>hn (by rw [hA,h];simp)
    rw [hA,zero_sub,map_neg]
    exact (Nat.add_le_add_right (alt_neg _ _) _).trans (hb hB)
  by_cases hB:B=0
  · rw [hB,sub_zero];exact ha hA
  specialize ha hA
  specialize hb hB
  rw [sub_eq_add_neg,map_add,map_neg]
  have:=Cubic.Grid.Arc.alt_sum (em A) (-(em B)) N
  have:=alt_neg (em B) N
  omega

theorem Price.add (ha:Price N n H A) (hb:Price N n H B) :
    Price N n H (A+B) := by
  intro hn
  by_cases hA:A=0
  · rw [hA,zero_add] at hn ⊢
    exact hb hn
  by_cases hB:B=0
  · rw [hB,add_zero];exact ha hA
  specialize ha hA
  specialize hb hB
  rw [map_add]
  have:=Cubic.Grid.Arc.alt_sum (em A) (em B) N
  omega

theorem Price.diff (ha:Price N n H A) : Price N (n+N) H (δ A) := by
  intro hn
  specialize ha (fun he=>hn (by rw [he,map_zero]))
  have:=alt_part_y A hn N
  omega

theorem Price.minor (ha:Price N 0 H A) (hb:Price N 0 H B) :
    Price N N (2*H) (axisMinor A B) := by
  rw [two_mul]
  simpa only [zero_add,axisMinor] using (ha.mul hb.diff).sub (hb.mul ha.diff)

theorem Price.triple (ha:Price N 0 H A) (hb:Price N 0 H B) (hc:Price N 0 H M) :
    Price N (3*N) (3*H) (axisPanel A B M) := by
  rw [show 3*H=2*H+H by ring,show 3*N=N+(N+N) by ring]
  unfold axisPanel
  simpa only [zero_add] using (((hb.minor hc).mul ha.diff.diff).add
    ((hc.minor ha).mul hb.diff.diff)).add ((ha.minor hb).mul hc.diff.diff)

theorem em_ne (ha:A≠0) : em A≠0:=by
  intro he
  have hh:=Cramer.forward_embed A
  rw [he,map_zero] at hh
  exact ha (Polynomial.C_eq_zero.mp hh.symm)

theorem Price.reduce (h:Price N n H (V*A)) (hv:V≠0) :
    Price N (n+Cramer.altitude N (em V)) H A := by
  intro ha
  specialize h (mul_ne_zero hv ha)
  rw [map_mul,Cramer.altitude_mul (em_ne hv) (em_ne ha)] at h
  omega

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube
variable {Z₁:Four k} {n:ℕ}
variable {A₁ B₁ C₁:Four k}


theorem Touch.order {P:Aster71.Plane.Cramer.Poly k} (hp:Touch a r P p) (hn:tick a^n∣ct a r P) : n≤p := by
  by_contra! he
  exact hp.top ((pow_dvd_pow _ he).trans hn)



end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
variable {N R:ℕ}
local notation "ht" => Cramer.altitude
variable {H:ℕ}

theorem empty_tag (a:k) (N:ℕ) :
    ht N (C (Polynomial.C a):Aster71.Plane.Cramer.Poly k)=0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun m hm => ?_
  have hl:=mem_support_iff.mp hm
  by_cases hz:m=0
  · simp [hz]
  simp [coeff_C,hz,Ne.symm hz] at hl

theorem cost_pow (F:Aster71.Plane.Cramer.Poly k) (n N:ℕ) : ht N (F^n) ≤ n*ht N F := by
  induction n with
  | zero =>
    have hr:=empty_tag (1:k) N
    rw [map_one,map_one] at hr
    simp [hr]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (alt_mul ..).trans (Nat.add_le_add_right ih _)

theorem pure_alt (hk:Tag.Pure K) (N:ℕ) : ht N (em K)=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [K.as_sum,map_sum]
  refine alt_sum fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have h₁: u 0=0:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hu).trans hk.1.le)
  have h₂: u 1=0:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hu).trans hk.2.le)
  rw [h₁,h₂,pow_zero,pow_zero,one_mul,one_mul]
  simp only [map_mul,map_pow,Cramer.embed,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply]
  change ht N (C (Polynomial.C (K.coeff u)) * (MvPolynomial.X 2 ^ u 2 * MvPolynomial.X 3 ^ u 3) : Aster71.Plane.Cramer.Poly k) ≤ _
  apply (alt_mul ..).trans
  rw [empty_tag,zero_add]
  refine (alt_mul ..).trans ((Nat.add_le_add (cost_pow ..) (cost_pow ..)).trans ?_)
  simp [Cramer.altitude,support_X,coeff_X,Finsupp.single_apply]

theorem tag_height (P:Aster71.Plane.Cramer.Poly k) (N:ℕ) :
    ht N (pderiv 2 P)≤ht N P := by
  refine Finset.sup_le fun m hm=>?_
  have hv : m + Finsupp.single 2 1 ∈ P.support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have h := term_alt N hv
  have hl : ((pderiv 2 P).coeff m).natDegree ≤ (P.coeff (m + Finsupp.single 2 1)).natDegree := by
    rw [coeff_pderiv]
    exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  simp [Finsupp.single_apply] at h
  exact (Nat.add_le_add_right hl _).trans h
end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
local notation "ct₀" => Cramer.tube
local notation "al" => Cramer.altitude
structure Screen (F P:Aster71.Plane.Cramer.Poly k):Prop where
  low:∀ N:ℕ,al N P≤al N F
  covers:∀ {a r:k} {n:ℕ}, tick a^n∣ct₀ a r F→tick a^n∣ct₀ a r P

theorem screen_base (F:Aster71.Plane.Cramer.Poly k) : Screen F F := ⟨fun _=>le_rfl,fun h=>h⟩

theorem Screen.sub (hp:Screen F P) (hq:Screen F Q) : Screen F (P-Q) := by
  constructor
  · intro N
    rw [sub_eq_add_neg]
    exact alt_add (hp.low N) ((alt_neg ..).trans (hq.low N))
  intro a r n h
  rw [map_sub]
  exact dvd_sub (hp.covers h) (hq.covers h)

theorem Screen.scale (hp:Screen F P) (hk:Tag.Pure K) : Screen F (em K*P) := by
  constructor
  · intro N
    exact (alt_mul ..).trans (by rw [pure_alt hk,zero_add];exact hp.low N)
  intro a r n h
  rw [map_mul]
  exact dvd_mul_of_dvd_right (hp.covers h) _

theorem Screen.passed (hp:Screen F P) (s t:k) : Screen F (pass s t P) := by
  constructor
  · exact fun N=>(pass_altitude ..).trans (hp.low N)
  intro a r n h
  have hx:=map_dvd (pass s t) (hp.covers h)
  rwa [map_pow,show pass s t (tick a)=tick a by simp [tick,pass],pass_contact] at hx

theorem Screen.clipped (hp:Screen F (em A)) (s t:k) : Screen F (em (clip s t A)) := by
  simpa only [pass_lift,lift] using hp.passed s t

theorem Screen.cols (hp:Screen F (em A)) :
    Screen F (em (cs A)) ∧ Screen F (em (Panel.ct A)) ∧ Screen F (em (cu A)) := by
  simp only [cs,Panel.ct,cu,map_sub]
  exact ⟨(hp.clipped _ _).sub (hp.clipped _ _),(hp.clipped _ _).sub (hp.clipped _ _),
    ((hp.clipped _ _).sub (hp.clipped _ _)).sub ((hp.clipped _ _).sub (hp.clipped _ _))⟩

theorem Screen.price (hp:Screen F (em A)) (N:ℕ) : Price N 0 (al N F) A :=
  fun _=>hp.low N


theorem Screen.second (hp:Screen F P) : Screen F (pderiv 2 P) := by
  constructor
  · exact fun N=>(tag_height ..).trans (hp.low N)
  intro a r n h
  have hh:pderiv 2 (ct₀ a r P)=ct₀ a r (pderiv 2 P):=by
    clear h hp
    induction P using MvPolynomial.induction_on with
    | C c=>simp [Cramer.tube]
    | add P Q hp hq=>simp only [map_add,hp,hq]
    | mul_X P i hp =>
      have hx:pderiv 2 (ct₀ a r (MvPolynomial.X i))=
          ct₀ a r (pderiv 2 (MvPolynomial.X i)):=by
        fin_cases i <;> simp [Cramer.tube,pderiv_X,Pi.single_apply,pderiv_mul,pderiv_pow]
      simp only [map_mul,pderiv_mul,map_add,hp,hx]
  rw [←hh]
  exact tick_dvd (hp.covers h) 2

theorem screen_axis (hk:Tag.Pure K) (h:F=em K*P+em A) (hf:pderiv 2 P=0) :
    Screen F (em (axis A K)) := by
  have he:em (axis A K)=em K*pderiv 2 F-em (pderiv 2 K)*F:=by
    rw [axis,wr,h,map_add,pderiv_mul,hf,part_embed (.inl rfl),part_embed (.inl rfl),map_sub,map_mul,map_mul]
    ring
  rw [he]
  exact ((screen_base F).second.scale hk).sub ((screen_base F).scale (pure_part hk))

end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
local notation "δ" => pderiv (1:Fin 4)
variable {N H n:ℕ}
local notation "θ" => pderiv (3:Fin 4)

theorem tag_axis (A:Four k) :
    θ (em A)=em (θ A) := by
  induction A using MvPolynomial.induction_on with
  | C c=>simp [Cramer.embed]
  | add P Q hp hq=>simp only [map_add,hp,hq]
  | mul_X P i hp =>
    have hh:θ (em (MvPolynomial.X i))=em (θ (MvPolynomial.X i)) := by
      fin_cases i <;> simp [Cramer.embed,pderiv_X,Pi.single_apply]
    simp only [map_mul,pderiv_mul,hp,hh,map_add]

theorem axis_height (A:Four k) (N:ℕ) :
    Cramer.altitude N (em (θ A))≤Cramer.altitude N (em A) := by
  rw [←tag_axis]
  refine Finset.sup_le fun m hm=>?_
  have hv : m + Finsupp.single 3 1 ∈ (em A).support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have h := term_alt N hv
  have hl : ((θ (em A)).coeff m).natDegree ≤ ((em A).coeff (m + Finsupp.single 3 1)).natDegree := by
    rw [coeff_pderiv]
    exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  simp [Finsupp.single_apply] at h
  exact (Nat.add_le_add_right hl _).trans h

theorem Price.tag (h:Price N n H A) : Price N n H (θ A) := by
  intro hn
  exact (Nat.add_le_add_right (axis_height _ _) _).trans (h (fun hz=>hn (by rw [hz,map_zero])))

theorem stem_height (hv:V≠0) (hb:B≠0) (hx:stem A=V*B) (N:ℕ) :
    Cramer.altitude N (em B)+N+Cramer.altitude N (em V) ≤ 2*Cramer.altitude N (em A) := by
  have ha:=price_self A N
  have hh:=ha.minor ha.tag
  rw [←stem,hx] at hh
  rw [add_assoc]
  exact hh.reduce hv hb


end Radius
end
end
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G:Aster71.Plane.Cramer.Poly k}
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
private theorem twelve_fees : ∀ u:Fin 16,(39547098626652:ℤ) ≤
    toll12 293 139 17498 (155-u.val) := by decide +kernel

private theorem twelve_fixed : num 306 140 17500=58105542627 ∧
    num 293 139 17498=53161962000 ∧ cost 306 140 17500=148573436935572 ∧
    cost 293 139 17498=131073732644400 ∧ toll12 306 140 17500 155=41157356024532 :=
  by decide +kernel

theorem scene_twelve (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2)
    (hd:weightedTotalDegree total G≤13) (ht:degreeOf 3 G=2) :
    weightedTotalDegree total G≤12 := by
  by_contra! hn
  have he : weightedTotalDegree total G=13:=by omega
  obtain ⟨μ,hμ,hu⟩:=data_of_prime (value:=value) p.prime p.linear he hh ht h.sites
    (fun z hz=>h.degrees z (mem_filter.mp hz).1) p.runs
  have hw : Room 13 2 2 306 (2*140) 17500 := by constructor <;> decide
  have hc := hμ.balance hw (by decide : 2*140-2=2*139) (p:=586)
    (scene_scope h p hh hd Dp) (fun z hz=>h.hits z (mem_filter.mp hz).1)
    (fun i _=>show μ i≤155 from (hu i).trans Dp) Dp Dp Dp
  have hf:(I.card:ℤ)*39547098626652≤∑i∈I,toll12 293 139 17498 (155-μ i):=by
    have hs:=Finset.sum_le_sum (s:=I) (fun i _=>twelve_fees ⟨μ i,by have :=hu i;omega⟩)
    rwa [sum_const,nsmul_eq_mul] at hs
  obtain ⟨ha,hb,hw',hv,hq⟩:=twelve_fixed
  rw [show 306-13=293 by decide,show 17500-2=17498 by decide,ha,hb,hw',hv,hq] at hc
  have hg:=hμ.height_floor
  have hi:=h.size
  omega

end
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
section
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
variable {L W:Four k}

theorem coasting (ha:Aster71.Plane.Jet.Radius.Cleared (em W)) (hm:Fixed M) (hm':M≠0)
    (hd:Fixed D) (hd':D≠0) (hi:invariant U V D (M*W)) : W∣τ U V W := by
  apply (cleared_relative ha (hd.mul hm) (mul_ne_zero hd' hm')).dvd_of_dvd_mul_left
  refine ⟨τ U V D*M-D*τ U V M,?_⟩
  simp only [invariant,Tag.transport,pderiv_mul] at hi ⊢
  linear_combination hi

theorem passenger {w m n:Aster71.Plane.Cramer.Poly k} {a b:k}
    (hu:Fixed U) (hv:Fixed V) (hk:Tag.Pure K)
    (hc:Fixed L) (hl:L≠0) (hi:invariant U V L (axis A K))
    (hx:degreeOf 0 A≤3000000) (hm:Solid m) (hw:Aster71.Plane.Jet.Radius.Cleared w)
    (hn:em (axis A K)≠0) (he:em (axis A K)=m*w)
    (hp:pderiv 2 G=n*w) (hg:degreeOf 2 G=1) (ht:weightedTotalDegree total G≤13)
    (h:tick a∣ray a b w) :
    tick a∣ray a b (em V) ∧ tick a∣ray a b (em U) := by
  obtain ⟨hnn,hw',hd⟩:=eta_load hg hp
  have hf:Fixed (rate m 0):=⟨Nat.eq_zero_of_le_zero ((rate_limit m 0 2 Dp).trans hm.2.1.le),
    Nat.eq_zero_of_le_zero ((rate_limit m 0 3 Dp).trans hm.2.2.le)⟩
  have hwv:degreeOf 1 w=0:=Nat.eq_zero_of_le_zero
    ((degree_dvd (show w∣em (axis A K) by rw [he];exact dvd_mul_left ..) hn 1).trans
      (Cramer.degree_embed (axis A K) 1))
  have hxy:w=em (rate w 0):=by
    apply (Cramer.velocity k).injective
    rw [show Cramer.velocity k (em (rate w 0))=Polynomial.C (rate w 0) from Cramer.forward_embed _]
    exact Polynomial.eq_C_of_natDegree_eq_zero ((veldeg w).trans hwv)
  have hf':axis A K=rate m 0*rate w 0 := by
    have he':=Cramer.forward_embed (axis A K)
    change Cramer.velocity k (em (axis A K))=Polynomial.C (axis A K) at he'
    rw [he,map_mul,show Cramer.velocity k m=Polynomial.C (rate m 0) from
      Polynomial.eq_C_of_natDegree_eq_zero ((veldeg m).trans hm.1)] at he'
    have hg:=congrArg (fun p:Polynomial (Four k) => p.coeff 0) he'
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_C_zero,rate] using hg.symm
  have hlv:axis A K≠0:=fun he => hn (by rw [he,map_zero])
  have hl':rate m 0*rate w 0≠0:=hf' ▸ hlv
  have hw₂:degreeOf 2 (pderiv 2 G)≤0 :=by
    refine degreeOf_le_iff.mpr fun i hi => ?_
    have hh:i+Finsupp.single 2 1∈G.support := by
      by_contra hn
      apply mem_support_iff.mp hi
      simp [coeff_pderiv,notMem_support_iff.mp hn]
    have h':=monomial_le_degreeOf 2 hh
    simpa [hg] using h'
  rw [hp] at hw₂
  have h₂:= (degree_dvd (dvd_mul_left w n) (mul_ne_zero hnn hw') 2).trans hw₂
  have h₀:=(small_factor (show rate w 0∣axis A K by rw [hf'];exact dvd_mul_left ..) hlv 0).trans
    ((axis_degree hk A 0 (.inl rfl)).trans hx)
  rw [hf'] at hi
  rw [hxy] at hw h
  exact wheel_node hu hv hw (right_ne_zero_of_mul hl') h₀
    ((rate_limit w 0 1 Dp).trans (by change degreeOf 0 w≤16;omega))
    (Nat.eq_zero_of_le_zero ((rate_limit w 0 2 Dp).trans h₂))
    (coasting hw hf (left_ne_zero_of_mul hl') hc hl hi) h

end Radius
end
section
namespace Radius
open Panel
variable {A B:Four k} {a t:k} {M N W:Aster71.Plane.Cramer.Poly k}
local notation "η" => pderiv (2:Fin 4)

structure Tracked (F G:Aster71.Plane.Cramer.Poly k) : Prop where
  form : ∃ (K J U L R:Four k) (M N W:Aster71.Plane.Cramer.Poly k) (H:Four k) (a t:k),
    Tag.Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed L ∧ Fixed R ∧ degreeOf 1 R=0 ∧
    IsRelPrime U (L*R) ∧ lift a t K≠0 ∧
    rate F 1=K*(L*J*U) ∧ rate F 2=K*(L*J*(L*R)) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Aster71.Plane.Jet.Radius.Cleared W ∧
    N∣2*M*em (L*J*(L*R)) ∧ W∣kick G ∧
    Balance (em (L*J*(L*R))) (M*W) G ∧
    H≠0 ∧ stem (rate W 0)=L*R*H ∧ degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W ∧
    N≠0 ∧ W≠0 ∧ degreeOf 0 N+degreeOf 0 W+1≤weightedTotalDegree total G ∧
    invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)) ∧
    (full_axis K a t → ∃C₁:Four k,C₁≠0 ∧ grove (rate W 0)=(L*R)^3*C₁ ∧
      degreeOf 1 C₁+3*degreeOf 1 (L*R)+6≤3*degreeOf 0 W) ∧
    (∀a b:k, tick a∣ray a b W → tick a∣ray a b (em (L*R)) ∧ tick a∣ray a b (em U)) ∧
    ∃ A B C₀:Aster71.Plane.Cramer.Poly k,Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A B C₀

end Radius
end
end
section
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
open Panel
variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}

theorem embed_unit_back (hu:IsUnit (em A)) : IsUnit A := by
  simpa only [speed_embed,MvPolynomial.map_id] using hu.map (atSpeed (RingHom.id k) 0)

theorem Long.horizontal (h:Long (em A)) : Horizontal A := by
  intro B hb hd
  exact embed_unit_back (h _ (Nat.eq_zero_of_le_zero ((Cramer.degree_embed B 0).trans hb.le))
    (map_dvd (em) hd))

theorem Solid.pieces (h:Solid F) :
    Fixed (rate F 0) ∧ degreeOf 1 (rate F 0)=degreeOf 0 F := by
  refine ⟨⟨Nat.eq_zero_of_le_zero ((rate_limit F 0 2 Dp).trans h.2.1.le),
    Nat.eq_zero_of_le_zero ((rate_limit F 0 3 Dp).trans h.2.2.le)⟩,
    le_antisymm (rate_limit F 0 1 Dp) ?_⟩
  exact (congrArg (degreeOf 0) h.zero_part).trans_le (Cramer.degree_embed (rate F 0) 0)

theorem Solid.src_ne (h:Solid F) (hn:F≠0) : rate F 0≠0 := by
  intro he
  exact hn (h.zero_part.trans ((congrArg (em) he).trans (map_zero _)))

theorem Solid.square_free (h:Solid F) (hs:Squarefree F) : Squarefree (rate F 0) := by
  intro D hd
  apply embed_unit_back
  have hh:=map_dvd (em) hd
  rw [map_mul,←h.zero_part] at hh
  exact hs _ hh

theorem Bands.part (h:Bands H M A₀ B₀ I₀ W₀) (i:ℕ) : W₀ i∣H := by
  by_cases hi:i∈I₀
  · rw [h.src]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem W₀ hi) _
  rw [h.off i hi]
  exact one_dvd _

theorem Bands.perp (h:Bands H M A₀ B₀ I₀ W₀) (hf:Squarefree H) {i j:ℕ}
    (hi:i∈I₀) (hj:j∈I₀) (hne:i≠j) : IsRelPrime (W₀ i) (W₀ j) := by
  have hu : W₀ i*W₀ j ∣ H := by
    rw [h.src,←mul_prod_erase I₀ W₀ hi]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul_left _ (dvd_prod_of_mem W₀ (mem_erase.mpr ⟨Ne.symm hne,hj⟩))) _
  intro D ha hb
  exact hf _ ((mul_dvd_mul ha hb).trans hu)

theorem Bands.pieces (h:Bands H M A₀ B₀ I₀ W₀) (hs:Sheet H M) (hh:Solid H)
    (i:ℕ) : Fixed (rate (W₀ i) 0) ∧ Horizontal (rate (W₀ i) 0) ∧
      rate (W₀ i) 0≠0 ∧ Squarefree (rate (W₀ i) 0) ∧
      degreeOf 1 (rate (W₀ i) 0)=degreeOf 0 (W₀ i) := by
  have hw:=hh.factor hs.root_ne (h.part i)
  have hl:=h.horiz i
  rw [hw.zero_part] at hl
  exact ⟨hw.pieces.1,hl.horizontal,hw.src_ne (h.ne i),
    hw.square_free (fun D hd=>hs.free D (hd.trans (h.part i))),hw.pieces.2⟩

theorem Bands.disjoint (h:Bands H M A₀ B₀ I₀ W₀) (hs:Sheet H M) (hh:Solid H)
    {i j:ℕ} (hi:i∈I₀) (hj:j∈I₀) (hne:i≠j) :
      IsRelPrime (rate (W₀ i) 0) (rate (W₀ j) 0) := by
  have hw:=hh.factor hs.root_ne (h.part i)
  have hw':=hh.factor hs.root_ne (h.part j)
  have hv:=h.perp hs.free hi hj hne
  rw [hw.zero_part,hw'.zero_part] at hv
  intro D hd hv'
  exact embed_unit_back (hv (map_dvd (em) hd) (map_dvd (em) hv'))

end Radius
end
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G E H M N W L R B:Aster71.Plane.Cramer.Poly k} {d m n p q i:ℕ}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
theorem axis_spun_prune (hs:Spun B E (M*W) G) (he:E≠0) (hm:M*W≠0)
    (h₁:R*lin B E=E*H) (h₂:θ R=0) (h₃:η G=N*W)
    (h₄:E∣N^d*P) (h₅:M∣N^m) (h₆:N=Q*L) (h₇:L∣Q^n) :
    L∣P*4*R*δ G := by
  let T:=P*Q*W
  have hq:Q∣T:=dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hp:P∣T:=dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hn:N∣T^(1+n):=by
    rw [h₆,pow_add,pow_one]
    exact mul_dvd_mul hq (h₇.trans (pow_dvd_pow_of_dvd hq _))
  have he':E∣T^((1+n)*d+1) := by
    rw [pow_succ,pow_mul]
    exact h₄.trans (mul_dvd_mul (pow_dvd_pow_of_dvd hn _) hp)
  have hm':M*W∣T^((1+n)*m+1) := by
    rw [pow_succ,pow_mul]
    exact mul_dvd_mul (h₅.trans (pow_dvd_pow_of_dvd hn _)) (dvd_mul_left ..)
  exact axis_spun_dvd hs he hm h₁ h₂ (show P*η G=T*L by rw [h₃,h₆];unfold T;ring) he' hm'

variable {A D J U V Zeta:Four k}

theorem axis_horizontal (hz:Jet.Radius.Horizontal Zeta) (hZ:Fixed Zeta)
    (hp:P≠0) (hy:degreeOf 0 P=0) : IsRelPrime (em Zeta) P := by
  intro T ht hu
  have h₀:em Zeta≠0 := by
    have hz₀:Zeta≠0:=by
      intro he
      exact not_isUnit_zero (hz 0 (by simp) (by rw [he]))
    have hv:=Cramer.forward_embed Zeta
    intro h
    rw [h,map_zero] at hv
    exact hz₀ (Polynomial.C_eq_zero.mp hv.symm)
  have hs:=(solid_embed hZ).factor h₀ ht
  have he:degreeOf 0 T=0:=Nat.eq_zero_of_le_zero ((degree_dvd hu hp 0).trans hy.le)
  have hh:=hs.rate_div ht 0
  rw [rate,rate,show Cramer.velocity k (em Zeta)=Polynomial.C Zeta from Cramer.forward_embed _,
    Polynomial.coeff_C_zero] at hh
  rw [hs.zero_part]
  exact (hz _ (hs.pieces.2.trans he) hh).map (em)

theorem axis_sustain (hs:Spun (em (J*U)) (em (J*V)) (M*W) G)
    (he:em (J*V)≠0) (hm:M*W≠0)
    (hV:degreeOf 1 V=0) (h₃:η G=N*W)
    (h₄:em (J*V)∣N*θ (em (J*V))) (h₅:∃m:ℕ,M∣N^m)
    (h₆:N=Q*em Zeta) (h₇:em Zeta∣Q^n)
    (hz:Jet.Radius.Horizontal Zeta) (hZ:Fixed Zeta) (hd:Fixed (J*V))
    (hb:degreeOf 0 (em (J*V))<2130706433) : em Zeta∣δ G := by
  obtain ⟨z,hz',hh,_⟩:=head_coeff h₄ (solid_embed hd) he hb
  obtain ⟨m,hm'⟩:=h₅
  have h₁:em V*lin (em (J*U)) (em (J*V))=em (J*V)*lin (em U) (em V):=by
    simp only [lin,map_mul];ring
  have h₂:θ (em V)=0:=part_static ((panel_y _).trans hV)
  have hu:=axis_spun_prune hs he hm h₁ h₂ h₃ hh hm' h₆ h₇
  have h₀:em V≠0:=by rw [map_mul] at he;exact right_ne_zero_of_mul he
  have ht:(4:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 4).mp Dp
  have hv:(4:Aster71.Plane.Cramer.Poly k)≠0:=by
    rw [←map_ofNat C 4,←map_ofNat Polynomial.C 4]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr ht)
  apply (axis_horizontal hz hZ (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hz') hv) h₀) ?_).dvd_of_dvd_mul_left hu
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_mul_le ..).trans
  rw [panel_y,hV,add_zero]
  apply (degreeOf_mul_le ..).trans
  rw [←map_ofNat C 4]
  simp

end
section
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
theorem axis_plain (hp:Low P d 2 2) :
    P=em (rate P 2)*MvPolynomial.X 1^2+em (rate P 1)*MvPolynomial.X 1+em (rate P 0) := by
  have hv:(Cramer.velocity k P).natDegree≤2:=
    (veldeg P).trans_le (degreeOf_le_iff.mpr fun i hi=>(hp _ hi).2.1)
  have he:=Match.as_quad hv
  apply_fun (Cramer.velocity k).symm at he
  simp only [Match.quad,RingEquiv.symm_apply_apply,map_add,map_mul,map_pow,
    Cramer.from_C,Cramer.from_X] at he
  exact he

theorem axis_h_cap (hp:Low P d 2 2) (hq:G=P+Q*MvPolynomial.X 2) (x:ℕ) :
    Cramer.altitude x P ≤ altitude x G := by
  rw [Cramer.altitude,Finset.sup_le_iff]
  intro i hi
  have h₁: i 2=0:=(hp _ hi).2.2.1
  have h₂:G.coeff i=P.coeff i:=by
    rw [hq,MvPolynomial.coeff_add,coeff_mul_X',if_neg (by simpa [Finsupp.mem_support_iff] using h₁),add_zero]
  rw [←h₂]
  have h₃:i∈G.support:=mem_support_iff.mpr (by rwa [h₂,←mem_support_iff])
  simpa only [h₁,add_zero,altitude] using Finset.le_sup (f:=fun u=>
    (G.coeff u).natDegree+x*(u 0+u 1+u 2)) h₃

theorem axis_h_top (hp:Low P d 2 2) (hq:G=P+Q*MvPolynomial.X 2) (hn:Q≠0) (x:ℕ) :
    Cramer.altitude x Q + x ≤ altitude x G := by
  obtain ⟨u,hu,he⟩:=Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hn)
    (fun u=>(Q.coeff u).natDegree+x*(u 0+u 1))
  let v:=u+Finsupp.single 2 1
  have h₁:P.coeff v=0:=notMem_support_iff.mp (fun hv=> by
    have hz:=(hp _ hv).2.2.1
    simp [v,Finsupp.add_apply] at hz)
  have h₂:G.coeff v=Q.coeff u:=by
    rw [hq,MvPolynomial.coeff_add,h₁,zero_add]
    exact coeff_mul_X ..
  have h₃:v∈G.support:=mem_support_iff.mpr (by rwa [h₂,←mem_support_iff])
  have h₄: (G.coeff v).natDegree+x*(v 0+v 1+v 2) ≤ altitude x G :=
    Finset.le_sup (f:=fun i=>(G.coeff i).natDegree+x*(i 0+i 1+i 2)) h₃
  rw [h₂] at h₄
  simp [v,Finsupp.add_apply,Finsupp.single_apply,mul_add] at h₄
  rw [Cramer.altitude,he,mul_add]
  omega

theorem axis_rate_bound (hp:Low P d 2 2) (hi:i≤d) :
    degreeOf 1 (rate P i)+i ≤ d := by
  by_cases hn:rate P i=0
  · simpa [hn] using hi
  have hv:Cramer.polar k (rate P i)≠0:=(map_ne_zero_iff _ (Cramer.polar_injective k)).mpr hn
  let n:=Cramer.altitude 0 P+1
  have hx:Cramer.altitude n P ≤ Cramer.altitude 0 P+n*d := by
    rw [Cramer.altitude,Finset.sup_le_iff]
    intro u hu
    apply Nat.add_le_add
    · have h:=(Finset.le_sup (f:=fun i=>(P.coeff i).natDegree+0*(i 0+i 1)) hu)
      simpa [Cramer.altitude] using h
    exact Nat.mul_le_mul_left _ (hp u hu).1
  have hw:= Cramer.polar_height P n i _ (show (Cramer.polar k (rate P i)).coeff
    (Cramer.polar k (rate P i)).natDegree≠0 from Polynomial.leadingCoeff_ne_zero.mpr hv)
  rw [Cramer.polar_natDegree] at hw
  by_contra! he
  have h:=Nat.mul_le_mul_right n (show d+1≤degreeOf 1 (rate P i)+i from he)
  rw [add_mul,one_mul,mul_comm d] at h
  unfold n at *
  omega
end
section
variable {Zeta:Four k} {e:ℕ}
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
theorem axis_rate_strip (hp:Low P d 2 2) (hq:Low Q d 0 2) (he:G=P+Q*MvPolynomial.X 2)
    (hz:Fixed Zeta) (h:em Zeta∣δ G) :
    Zeta∣rate P 1 ∧ Zeta∣rate P 2 := by
  have h₀:degreeOf 1 Q=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun i hi=>(hq i hi).2.1)
  have hh:δ G=lin (em (rate P 1)) (em (rate P 2)):=by
    rw [he,map_add,pderiv_mul,part_static h₀,pderiv_X_of_ne (by decide:(2:Fin 4)≠1)]
    conv_lhs=> lhs;rhs;rw [axis_plain hp]
    simp only [lin,pow_two,map_add,pderiv_mul,vv_embed,pderiv_X_self]
    ring
  rw [hh] at h
  have hw:Cramer.velocity k (lin (em (rate P 1)) (em (rate P 2)))=
      pc (rate P 1)+pc (2*rate P 2)*px:=by
    have hx (A:Four k):Cramer.velocity k (em A)=pc A:=Cramer.forward_embed _
    simp [lin,Cramer.velocity_X,hx,map_ofNat]
  have h₁:=(solid_embed hz).rate_div h 0
  have h₂:=(solid_embed hz).rate_div h 1
  have hv:Cramer.velocity k (em Zeta)=pc Zeta:=Cramer.forward_embed _
  rw [rate,rate,hv,hw] at h₁ h₂
  simp at h₁ h₂
  refine ⟨h₁,h₂.trans ?_⟩
  have ht:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hu:IsUnit (2:Four k):=by rw [←map_ofNat C 2];exact (isUnit_iff_ne_zero.mpr ht).map C
  simpa using mul_dvd_mul_right (show (2:Four k)∣1 from hu.dvd) (rate P 2)

theorem axis_rate_coprime (hp:Low P d 2 2) (he:G=P+Q*MvPolynomial.X 2) (hg:Prime G)
    (hd:degreeOf 2 G=1) (hz:Fixed Zeta) (hn:Zeta≠0)
    (h₁:Zeta∣rate P 1) (h₂:Zeta∣rate P 2) (h₃:em Zeta∣Q) : IsRelPrime Zeta (rate P 0) := by
  intro T ht ha
  have hT:=hz.factor hn ht
  have hm:em T∣G:=by
    rw [he,axis_plain hp]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (map_dvd (em) (ht.trans h₂)) _)
      (dvd_mul_of_dvd_left (map_dvd (em) (ht.trans h₁)) _)) (map_dvd (em) ha))
        (dvd_mul_of_dvd_left ((map_dvd (em) ht).trans h₃) _)
  apply embed_unit_back
  by_contra hx
  obtain ⟨R,hR⟩:=hm
  have hv:=(hg.irreducible.isUnit_or_isUnit hR).resolve_left hx
  have hy:G∣em T:=by
    rw [hR]
    simpa using mul_dvd_mul_left (em T) (show R∣1 from hv.dvd)
  have hs:=degree_dvd hy (ne_zero_of_dvd_ne_zero hg.ne_zero (show em T∣G from ⟨_,hR⟩)) 2
  rw [hd,(solid_embed hT).2.1] at hs
  omega

theorem axis_rate_quot (hp:Low P d 2 2) (hz:Zeta≠0) (hh:Zeta∣rate P i)
    (ht:degreeOf 1 Zeta=e) (he:e+i≤d) :
    ∃U:Four k,rate P i=Zeta*U ∧ degreeOf 1 U+i+e≤d := by
  obtain ⟨U,hU⟩:=hh
  refine ⟨U,hU,?_⟩
  by_cases hu:U=0
  · rw [hu,degreeOf_zero];omega
  have h:=axis_rate_bound hp (show i≤d by omega)
  rw [hU,degreeOf_mul_eq hz hu,ht] at h
  omega
end
section
open Koala29.Contact.Syl
open Cramer (Frozen incl)
variable {a r:k}
local notation "xc" => Polynomial.C Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
theorem axis_plain_low (hp:Low P d 2 2) (hq:G=P+Q*MvPolynomial.X 2) (h:tick a^n∣tube a r G) :
    Koala29.Contact.Syl.ordinary (px*(px*Cubic.Grid.Arc.spot a r (rate P 2)+xc*Cubic.Grid.Arc.spot a r (rate P 1))+
        pc (px^2)*Cubic.Grid.Arc.spot a r (rate P 0)) (n+2) := by
  have he:=map_dvd zeroes h
  rw [map_pow,lower,show zeroes (tick a)=tick a by simp [zeroes,tick]] at he
  rw [hq,map_add,map_mul,show ray a r (MvPolynomial.X 2)=0 by simp [ray],mul_zero,add_zero] at he
  rw [axis_plain hp,map_add,map_add,map_mul,map_mul,map_pow,show ray a r (MvPolynomial.X 1)=MvPolynomial.X 1 by simp [ray]] at he
  have hw:=map_dvd (window a 0 px) he
  have hs (j:ℕ):degreeOf 1 (em (rate P j))=0:=
    Nat.eq_zero_of_le_zero (Cramer.degree_embed _ _)
  rw [map_pow,lens_tick,
    map_add,map_add,map_mul,map_mul,map_pow,
    show window a 0 px (MvPolynomial.X 1)=px by simp [window],lens_ray _ _ (hs 2),lens_ray _ _ (hs 1),
    lens_ray _ _ (hs 0)] at hw
  have hf (i:ℕ):degreeOf 2 (rate P i)=0:=Nat.eq_zero_of_le_zero
    ((rate_limit P i 2 Dp).trans hp.free.le)
  rw [lens_rate _ _ (hf 2),lens_rate _ _ (hf 1),lens_rate _ _ (hf 0)] at hw
  rw [ordinary_iff,pow_add]
  obtain ⟨U,hU⟩:=hw
  refine ⟨U,?_⟩
  unfold zoom at hU
  simp only [zoom,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.X_comp,
    Polynomial.C_comp]
  rw [map_pow]
  linear_combination xc^2*hU


variable {ι:Type} {I:Finset ι} {site value:ι→k} {u b:ι→ℕ} {v:ℕ}
theorem axis_rate_point (hp:Low P d 2 2) (he:G=P+Q*MvPolynomial.X 2)
    (hz:Zeta≠0) (h₁:Zeta∣rate P 1) (h₂:Zeta∣rate P 2)
    (ht:degreeOf 1 Zeta=e) (hd:e+2≤d) (hb:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a r Zeta) m) (hm:m≤e)
    (hc:tick a^n∣tube a r G) :
    px^axisResidue (Cubic.Grid.Arc.spot a r Zeta) n e m ∣
      Polynomial.resultant (Cubic.Grid.Arc.spot a r Zeta) (Cubic.Grid.Arc.spot a r (rate P 0)) e d := by
  obtain ⟨U,hU,hu⟩:=axis_rate_quot hp hz h₁ ht (by omega)
  obtain ⟨V,hV,hv⟩:=axis_rate_quot hp hz h₂ ht (by omega)
  have hh:=axis_plain_low hp he hc
  rw [hU,hV,map_mul,map_mul] at hh
  exact axis_residue hh hb hm (by rw [spot_degree,ht]) (by rwa [spot_degree]) (by rwa [spot_degree])

end
end
end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d e:ℕ}
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
theorem axis_spot_sum (hp:IsRelPrime W (rate P 0)) (ht:degreeOf 1 W=e) (he:0<e)
    (hd:degreeOf 1 (rate P 0)≤d) (v L:ℕ) (hv:d*v≤L) (hL:altitude v P≤L)
    (hi:Set.InjOn site I) (hc:∀ i∈I, (Polynomial.X:(Frozen k)[X])^(m i)∣
      resultant (Cubic.Grid.Arc.spot (site i) (value i) W) (Cubic.Grid.Arc.spot (site i) (value i) (rate P 0)) e d) :
    (∑i∈I,m i)+d*e*v ≤ e*L+d*altitude v (embed k W) := by
  have ha:(polar k (rate P 0)).natDegree≤d := (polar_natDegree _).trans_le hd
  have hE:(polar k W).natDegree=e := (polar_natDegree _).trans ht
  have hn:=Koala29.Contact.resultant_ne_of_isRelPrime (show 0<(polar k W).natDegree by omega) ha (polar_prime hp)
  have hs:Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) I := by
    intro i hi' j hj' hh
    exact hi hi' hj' ((Aster71.Plane.Cramer.incl k).injective hh)
  have hm:=charge_length (m:=m) hn hs (by
    intro i hi'
    rw [←xd_taylor,←moved_resultant (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) ha,hE]
    exact hc i hi')
  rw [hE] at hm
  have hw:=weighted_spot W v
  have hw':=hw _ (show (polar k W).coeff (polar k W).natDegree≠0 from leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0<(polar k W).natDegree by omega)))
  have hk:e*v≤altitude v (embed k W) := by rw [←hE];exact (Nat.le_add_left _ _).trans hw'
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hk
  obtain ⟨y,hy⟩:=Nat.exists_eq_add_of_le hv
  have hq:weighted (polar k (rate P 0)) v L:=fun i hi=>(weighted_low P v i hi).trans hL
  rw [hz] at hw ⊢
  rw [hy] at hq ⊢
  exact (Nat.add_le_add_right (hm.trans (degree_resultant hw hq)) _).trans (le_of_eq (by ring))

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G E H M N W L R B:Aster71.Plane.Cramer.Poly k} {d m n p q i:ℕ}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
variable {Zeta:Four k} {e:ℕ}
open Koala29.Contact.Syl
open Cramer (Frozen incl)
variable {a r:k}
local notation "xc" => Polynomial.C Polynomial.X
variable {ι:Type} {I:Finset ι} {site value:ι→k} {u b:ι→ℕ} {v:ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
theorem axis_rate_bill (hg:Prime G) (hw:degreeOf 2 G=1)
    (hsize:limited d 2 2 G) (hv:d*v≤altitude v G)
    (hz:Zeta≠0) (hZ:Fixed Zeta) (h₁:em Zeta∣δ G) (h₂:em Zeta∣η G)
    (ht:degreeOf 1 Zeta=e) (hd:e+2≤d)
    (hi:Set.InjOn site I)
    (hb:∀i∈I,Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot (site i) (value i) Zeta) (b i)) (hm:∀i∈I,b i≤e)
    (hc:∀i∈I,tick (site i)^(u i)∣tube (site i) (value i) G) :
    (∑i∈I,axisResidue (Cubic.Grid.Arc.spot (site i) (value i) Zeta) (u i) e (b i)) + d*e*v ≤
    e*altitude v G+d*Cramer.altitude v (em Zeta) := by
  by_cases he:e=0
  · have hh:∀i∈I,axisResidue (Cubic.Grid.Arc.spot (site i) (value i) Zeta) (u i) e (b i)=0:=by
      intro i hi
      have hh:=hm i hi
      simp [axisResidue,show b i=0 by omega]
    rw [Finset.sum_eq_zero hh,he];simp
  obtain ⟨P,Q,hpq,hp,hq,_⟩:=linear_parts hsize hw
  have hη:η G=Q:=by rw [hpq,map_add,pderiv_mul,hp.deriv,hq.deriv,pderiv_X_self];ring
  rw [hη] at h₂
  obtain ⟨h₃,h₄⟩:=axis_rate_strip hp hq hpq hZ h₁
  have hr:=axis_rate_coprime hp hpq hg hw hZ hz h₃ h₄ h₂
  have hd':degreeOf 1 (rate P 0)≤d:=axis_rate_bound hp (Nat.zero_le _)
  exact axis_spot_sum (m:=fun i=>axisResidue (Cubic.Grid.Arc.spot (site i) (value i) Zeta) (u i) e (b i))
    (value:=value) hr ht (by omega) hd' v _ hv (axis_h_cap hp hpq v) hi
    (fun i hi=>axis_rate_point hp hpq hz h₃ h₄ ht hd (hb i hi) (hm i hi) (hc i hi))

end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
variable {N H : ℕ} {z : (Polynomial K)} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate
local notation "xx" => Polynomial.X
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem stripe_cut [CharP K 2130706433]
    (hf:fiber P≠0) (hd:P.natDegree≤d) (he:Q.natDegree≤d) (hm:d<2130706433)
    (hw:C (xx:(Polynomial K)) ∣ mark P Q) :
    ∃ (a:K) (B:(Polynomial K)[X]), Q+P*C (C a)=C xx*B ∧ B.natDegree≤d := by
  have hh:=(fiber_clear _).mp hw
  have h:fiber P*(fiber Q).derivative-fiber Q*(fiber P).derivative=0:=by
    simpa only [fiber,mark,Polynomial.map_sub,Polynomial.map_mul,derivative_map] using hh
  obtain ⟨a,ha⟩:=euler_ratio hf (natDegree_map_le.trans_lt (hd.trans_lt hm))
    (natDegree_map_le.trans_lt (he.trans_lt hm)) h
  have hv:C (xx:(Polynomial K))∣Q+P*C (C (-a)):=by
    rw [fiber_clear]
    unfold fiber at ha ⊢
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,show (evalRingHom (0:K)) (C (-a))=-a from eval_C,ha]
    simp [mul_comm]
  obtain ⟨B,hB⟩:=hv
  refine ⟨-a,B,hB,?_⟩
  have ht:(Q+P*C (C (-a))).natDegree≤d:=
    natDegree_add_le _ _ |>.trans (max_le he ((natDegree_mul_le ..).trans (by simp;exact hd)))
  rwa [hB,natDegree_C_mul (X_ne_zero)] at ht

theorem stripe_resultant [CharP K 2130706433] {m:ℕ}
    (hf:fiber P≠0) (hd:P.natDegree≤d) (he:Q.natDegree≤d) (hm:d<2130706433)
    (hp:Koala29.Contact.Syl.ordinary P n) (hq:Koala29.Contact.Syl.ordinary Q m) (hn:n≤d) (hl:m≤n)
    (hw:C (xx:(Polynomial K))^r ∣ mark P Q) :
    (xx:(Polynomial K))^(r*d+n*(m-r))∣resultant P Q d d := by
  induction r generalizing Q m with
  | zero=>simp only [Nat.zero_mul,zero_add,Nat.sub_zero];exact order_resultant hn hp hq
  | succ r ih=>
    obtain ⟨a,B,hB,hb⟩:=stripe_cut hf hd he hm
      (dvd_trans (dvd_pow_self _ (by omega : r+1≠0)) hw)
    have hw':C (xx:(Polynomial K))^r∣mark P B:=by
      have hx:mark P Q=C xx*mark P B:=by
        calc
          _ = mark P (Q+P*C (C a)) := by simp only [mark,map_add,derivative_mul,derivative_C];ring
          _ = _ := by rw [hB];simp only [mark,derivative_mul,derivative_C];ring
      rwa [hx,pow_succ',mul_dvd_mul_iff_left (C_ne_zero.mpr X_ne_zero)] at hw
    have hy:Koala29.Contact.Syl.ordinary B (m-1):=by
      intro j
      have hs:xx^(m-j)∣(Q+P*C (C a)).coeff j:=by
        rw [coeff_add,coeff_mul_C]
        exact dvd_add (hq j) (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans (hp j)) _)
      rw [hB,coeff_C_mul] at hs
      by_cases ht:j< m
      · rwa [show m-j=(m-1-j)+1 by omega,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at hs
      simp [show m-1-j=0 by omega]
    have hs:=ih hb hy (by omega) hw'
    rw [←resultant_add_mul_right P Q (C (C a)) d d (by simp) hd,hB,resultant_C_mul_right]
    rw [show m-(r+1)=m-1-r by omega,Nat.succ_mul,add_comm (r*d),add_assoc,pow_add]
    exact mul_dvd_mul_left _ hs

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
open Koala29.Contact.Syl
open Cramer (polar incl Frozen)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C

theorem cleared_fiber (ha:Aster71.Plane.Jet.Radius.Cleared (em A)) (a b:k) : fiber (Cubic.Grid.Arc.spot a b A)≠0 := by
  have hn:MvPolynomial.X 0-C a≠(0:Four k) := by
    intro hz
    have he:=congrArg (degreeOf 0) (sub_eq_zero.mp hz)
    simp at he
  have hx:Fixed (MvPolynomial.X 0-C a : Four k):=by
    constructor <;>exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (by simp [degreeOf_X]))
  have hrel:=Cramer.polar_prime (cleared_relative ha hx hn)
  have hf:polar k (MvPolynomial.X 0-C a)=pc (px-pc (Aster71.Plane.Cramer.incl k a)) := by
    rw [map_sub]
    simp [Cramer.polar]
  rw [hf] at hrel
  intro h
  have hu:=hrel (moved_collapse (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k A) h) (dvd_refl _)
  have hi:=hu.map (Polynomial.evalRingHom 0)
  have hj:=hi.map (Polynomial.evalRingHom (Aster71.Plane.Cramer.incl k a))
  simpa using hj

open Polynomial (resultant)
open Polynomial
theorem stripe_projection {p r:ℕ} {a b:k}
    (h:Aster71.Plane.Jet.Radius.Cleared (em A)) (hr:IsRelPrime U V) (hi:invariant U V A B)
    (ht:degreeOf 1 A≤d) (hb:degreeOf 1 B≤d) (h₀:d<2130706433)
    (hx:pc (px:(Polynomial (Frozen k)))^r∣Cubic.Grid.Arc.spot a b V)
    (hp:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a b A) p) (hq:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a b B) p) (hd:p≤d) :
    (px:(Polynomial (Frozen k)))^(r*d+p*(p-r))∣resultant (Cubic.Grid.Arc.spot a b A) (Cubic.Grid.Arc.spot a b B) d d := by
  letI : CharP (Frozen k) 2130706433 :=
    charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective 2130706433
  refine stripe_resultant (cleared_fiber h a b) ((spot_degree ..).trans_le ht)
    ((spot_degree ..).trans_le hb) h₀ hp hq hd le_rfl ?_
  have hh:=hx.trans (map_dvd (Cubic.Grid.Arc.spot a b) (axis_content hr hi))
  simpa only [axisMinor,map_sub,map_mul,spot_partial,mark] using hh
end Radius
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Six
open Finset Cramer
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
structure Cost where
  e:ℕ
  D:ℕ
  B:ℕ
  L:ℕ
  n:ℕ
  j:ℕ
  a:ℕ
  b:ℕ
  c:ℕ

namespace Cost
def w (s:Cost):=s.a+s.b+s.c
def base (s:Cost):=(s.a*(s.j+2)+s.b*(s.e+2)+6*s.c)*132162
def K (s:Cost):=cells (s.D-6) (s.B-2) (s.L-1)
def house (s:Cost):=132162*degrees (s.D-6) (s.B-2) (s.L-1)+
    s.n*178305*(cells s.D s.B s.L-s.K)
def price (s:Cost) (u:ℕ) (f:Bool):=
  if s.e=2 ∨ s.e=3 then u-(if f then s.j else s.e)
  else s.a*rise (if f then s.j else s.e) u+s.b*rise s.e u
def cash (s:Cost) (u:ℕ):=toll (s.D-6) (s.B-2) (s.L-1) (s.n-u)
def full (s:Cost):=toll s.D s.B s.L s.n
def roof (s:Cost) (f:Bool):=univ.sup (fun u:Fin 9=>
  s.w*s.full-(s.price u.val f*s.K+s.w*s.cash u.val))
def Valid (s:Cost) : Prop :=
  6≤ s.D ∧ 2≤ s.B ∧ 1≤ s.L ∧ s.B-2≤ s.D-6 ∧ s.B≤ s.D ∧
  bound 6 s.D s.B s.L < 45000000000000000 ∧
  s.j≤ s.e ∧ (s.e=2 ∨ s.e=3→s.j+2=s.e ∧ s.a=1 ∧ s.b=1) ∧
  s.roof true ≤ s.roof false ∧
  s.w*(132162*degrees s.D s.B s.L)+
    (262144-178305)*s.roof false+178305*s.roof true <
    s.base*s.K+s.w*s.house
instance (s:Cost) : Decidable s.Valid := by unfold Valid; infer_instance
end Cost

def row : ℕ → Cost
  | 0=>⟨0,733,165,2980,556,0,729,0,271⟩
  | 1=>⟨1,739,166,2979,496,0,629,371,0⟩
  | 2=>⟨2,428,120,3023,246,0,1,1,0⟩
  | 3=>⟨3,428,120,3023,246,1,1,1,0⟩
  | _=>⟨4,380,106,3032,218,3,4985,5015,0⟩

theorem checks {e:ℕ} (he:e≤4) : ∃s:Cost,s.e=e ∧ s.Valid := by
  refine ⟨row e,?_⟩
  interval_cases e <;> decide +kernel

end
section
open scoped Classical
variable {ι:Type} {I L:Finset ι} {μ:ι→ℕ} {s:Cost} {H:ℕ}
set_option maxHeartbeats 590000
set_option maxRecDepth 8500
section
private theorem roofs {U V:ℕ} (hi:I.card≤262144) (hl:L⊆I) (hh:178305≤L.card)
    (hu:U≤V) :
    (∑i∈I,if i∈L then U else V)≤(262144-178305)*V+178305*U := by
  have he:(∑i∈I,if i∈L then U else V)+L.card*(V-U)=I.card*V:=by
    have hd:(∑i∈I,if i∈L then V-U else 0)=L.card*(V-U):=by
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hl,sum_const,smul_eq_mul]
    rw [←hd,←sum_add_distrib,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi=>by split <;> omega)
  have hm:=Nat.mul_le_mul_right V hi
  have hc:=Nat.mul_le_mul_right (V-U) hh
  have hg:=congrArg (178305*·) (Nat.add_sub_of_le hu)
  rw [mul_add] at hg
  omega

private theorem wages {A C H K Zeta W M V R B T:ℕ}
    (ha:A+C≤W*H) (hc:H*K+Zeta+T≤B+M*R)
    (he:M*(W*R)≤A*K+W*T+V) (hp:W*B+V<C*K+W*Zeta) : False := by
  have hh:=Nat.mul_le_mul_right K ha
  rw [add_mul,mul_assoc W H] at hh
  have hz:=Nat.mul_le_mul_left W hc
  rw [mul_add,mul_add,mul_add,mul_left_comm W M] at hz
  omega

theorem Cost.collision (hs:s.Valid) (hi:I.card≤262144) (hl:L⊆I) (hh:178305≤L.card)
    (hu:∀i∈I,μ i≤8)
    (ha:(∑i∈I,s.price (μ i) (decide (i∈L)))+s.base ≤ s.w*H)
    (hc:H*s.K+s.house+(∑i∈I,s.cash (μ i)) ≤
      132162*degrees s.D s.B s.L+I.card*s.full) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,hr,hp⟩:=hs
  rw [add_assoc] at hp
  refine wages ha hc ?_ hp
  have ht:(∑i∈I,s.w*s.full) ≤ ∑i∈I,
      ((s.price (μ i) (decide (i∈L))*s.K+s.w*s.cash (μ i))+
        if i∈L then s.roof true else s.roof false):=by
    refine sum_le_sum fun i hi' => ?_
    have hb:=le_sup (s:=univ) (f:=fun u:Fin 9=>
      s.w*s.full-(s.price u.val (decide (i∈L))*s.K+s.w*s.cash u.val)) (mem_univ ⟨μ i,by have := hu i hi';omega⟩)
    change s.w*s.full-(s.price (μ i) (decide (i∈L))*s.K+s.w*s.cash (μ i)) ≤
      s.roof (decide (i∈L)) at hb
    have hd:s.roof (decide (i∈L)) = if i∈L then s.roof true else s.roof false := by
      by_cases h:i∈L <;> simp [h]
    rw [hd] at hb
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,←sum_mul,←Finset.mul_sum] at ht
  exact ht.trans (Nat.add_le_add_left (roofs hi hl hh hr) _)

end
section
def Cost.Line (s:Cost) (u:ℕ) (c:ℕ→ℕ) : Prop :=
  if s.e=2 ∨ s.e=3 then ∃p:Bool,c=strideFee u p else c=fun i=>rise i u

theorem Cost.local_price {u:ℕ} {c:ℕ→ℕ} (hs:s.Valid) (hc:s.Line u c) (f:Bool) :
    s.price u f ≤ s.a*(if f then c s.j else c s.e)+s.b*c s.e := by
  unfold Line at hc
  unfold price
  by_cases he:s.e=2 ∨ s.e=3
  · rw [if_pos he] at hc ⊢
    obtain ⟨p,rfl⟩:=hc
    obtain ⟨hj,ha,hb⟩:=hs.2.2.2.2.2.2.2.1 he
    rw [ha,hb,one_mul,one_mul,←hj]
    have :=stride_right u p s.j
    have :=stride_left u p (s.j+2)
    cases f <;> simp <;> omega
  rw [if_neg he] at hc ⊢
  subst c
  cases f <;> simp

theorem Cost.line_bound {c:ι→ℕ→ℕ} (hs:s.Valid) (hh:6*132162≤H)
    (hc:∀i∈I,s.Line (μ i) (c i)) (ht:TopAccount I L c H s.e) :
    (∑i∈I,s.price (μ i) (decide (i∈L)))+s.base ≤ s.w*H := by
  have h₁:=ht s.j hs.2.2.2.2.2.2.1
  have h₂:(∑i∈I,c i s.e)+(s.e+2)*132162 ≤ H :=by simpa using ht s.e le_rfl
  have hp:(∑i∈I,s.price (μ i) (decide (i∈L))) ≤
      ∑i∈I,(s.a*(if i∈L then c i s.j else c i s.e)+s.b*c i s.e) := by
    refine sum_le_sum fun i hi=>?_
    simpa using Cost.local_price hs (hc i hi) (decide (i∈L))
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hp
  have h₃:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left s.a h₁)
    (Nat.mul_le_mul_left s.b h₂)) (Nat.mul_le_mul_left s.c hh)
  unfold base w
  exact (Nat.add_le_add_right hp _).trans ((le_of_eq (by ring)).trans (h₃.trans_eq (by ring)))

end
end
end Aster71.Plane.Cubic.Grid.Arc.Six
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
open Koala29.Contact.Syl
open Cramer (base embed_base base_degree)
variable {L O H N E:Aster71.Plane.Cramer.Poly k}

theorem Horizontal.power (ha:Horizontal A) (hs:Squarefree A) (hl:Solid L)
    {n:ℕ} {B:Polynomial k} (hb:B≠0) (h:em A∣L^n*C B) : em A∣L := by
  have hh:Aster71.Plane.Cramer.base k B≠0:=by
    intro he
    have hx:=embed_base B
    rw [he,map_zero] at hx
    exact hb (C_injective _ _ (hx.symm.trans (map_zero _).symm))
  have hx:=ha.relative hh (base_degree B 1 Dp)
  rw [hl.zero_part,←embed_base,←map_pow,←map_mul] at h
  have ht:A∣rate L 0^n*Aster71.Plane.Cramer.base k B := by
    simpa only [speed_embed,MvPolynomial.map_id] using map_dvd (atSpeed (RingHom.id k) 0) h
  have hd:=hs.isRadical n (rate L 0) (hx.dvd_of_dvd_mul_right ht)
  rw [hl.zero_part]
  exact map_dvd (em) hd

theorem Horizontal.dichotomy (ha:Horizontal A) (hn:A≠0) (hd:degreeOf 1 A≤3)
    (hl:Solid L) {n:ℕ} {B:Polynomial k} (hb:B≠0) (h:em A∣L^n*C B) :
    em A∣L ∨ ∀a b:k, ∃j:ℕ, Sharp (Cubic.Grid.Arc.spot a b A) j := by
  by_cases hh:∀P:Four k,Prime P→P∣A→degreeOf 1 P≤1
  · exact .inr (ha.linear hn hh)
  push Not at hh
  obtain ⟨P,hp,hA,h₂⟩:=hh
  exact .inl (ha.power (ha.small hn hd hp h₂ hA) hl hb h)

theorem Partition.low_ground
    (h:Partition N E (lin (em (D*U)) (em (D*V))) L O H)
    (hr:IsRelPrime U V) (hn:N≠0)
    (he:em (D*V)∣N*pderiv 0 (em (D*V))) (hs:Solid (em (D*V))) (hd:em (D*V)≠0)
    (hy:degreeOf 0 (em (D*V))<2130706433) (ha:Horizontal A) (had:degreeOf 1 A≤3) (hdv:A∣D) :
    em A∣L ∨ ∀a b:k, ∃j:ℕ, Sharp (Cubic.Grid.Arc.spot a b A) j := by
  obtain ⟨B,n,hB,hg⟩:=h.ground hr hn he hs hd hy
  have hna:A≠0:=ne_zero_of_dvd_ne_zero (show D≠0 by rintro rfl;simp at hd) hdv
  exact ha.dichotomy hna had h.lower hB ((map_dvd (em) hdv).trans hg)

end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
structure FlatRank (F:Aster71.Plane.Cramer.Poly k) : Prop where
  form : ∃ (K J U G R:Four k) (a b:k), Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed G ∧ Fixed R ∧
    Horizontal G ∧ degreeOf 1 R=0 ∧ IsRelPrime U (G*R) ∧
    rate F 1=K*(G*J)*U ∧ rate F 2=K*(G*J)*(G*R) ∧
    Central U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R)) ∧
    LastAxis U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R)) ∧
    lift a b K≠0 ∧
    let Z₀:=shade K (rate F 0) a b
    axisPanel (cs Z₀) (ct Z₀) (cu Z₀) ≠0

theorem ranked_horizontal (h:Scene Γ g S T I site value F) (hr:Ranked F) : FlatRank F := by
  obtain ⟨K,J,U,L,R,s,t,hk,hj,hu,hl,hR,hRy,hrp,h₁,h₂,hc,hf,hkl,hp⟩:=hr.form
  have hn:L≠0:=by intro he;apply h.rate_ne;rw [h₂,he];ring
  obtain ⟨A,B,hAB,hA,hb⟩:=horizontal_part hn
  subst L
  have hB:=hl.factor hn (dvd_mul_left ..)
  have ha:=hl.factor hn (dvd_mul_right ..)
  refine ⟨K,B*J,U,A,B*R,s,t,hk,hB.mul hj,hu,ha,hB.mul hR,hA,
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by omega)),?_,?_,?_,?_,?_,hkl,hp⟩
  · rwa [←mul_assoc]
  · rwa [←mul_assoc A B J]
  · rwa [←mul_assoc A B J,←mul_assoc A B R]
  · rwa [←mul_assoc A B J,←mul_assoc A B R]
  · rwa [←mul_assoc A B J,←mul_assoc A B R]

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
local notation "px" => Polynomial.X
variable {K:Type} [Field K] {P Q H:(Polynomial K)[X]} {R:(Polynomial K)} {d g n:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem fiber_slice (h:Q≠0) (hp:px^(P.natDegree+Q.natDegree)∣fiber P*fiber Q)
    (hf:fiber Q≠0) : px^P.natDegree∣fiber P := by
  have hh:=FiniteMultiplicity.of_not_isUnit (prime_X (R:=K)).not_unit hf
  obtain ⟨v,hv,hv'⟩:=hh.exists_eq_pow_mul_and_not_dvd
  let m:=multiplicity (px:(Polynomial K)) (fiber Q)
  have hn:m≤Q.natDegree:=by
    have hh:=natDegree_le_of_dvd (show (px:(Polynomial K))^m∣fiber Q from ⟨v,hv⟩) hf
    rw [natDegree_X_pow] at hh
    exact hh.trans (natDegree_map_le ..)
  have hd:=(pow_dvd_pow (px:(Polynomial K)) (Nat.add_le_add_left hn P.natDegree)).trans hp
  rw [pow_add,hv,mul_comm (fiber P),mul_assoc,mul_comm _ ((px:(Polynomial K))^m),
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hd
  exact (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hv').pow_left.dvd_of_dvd_mul_left hd

def Front (P:(Polynomial K)[X]) := fiber P≠0 ∧ px^P.natDegree∣fiber P

theorem Front.part (hh:Front H) (hd:P∣H) : Front P := by
  obtain ⟨Q,rfl⟩:=hd
  obtain ⟨h₁,h₂⟩:=hh
  have he:P*Q≠0:=by intro he;exact h₁ (by simp [he,fiber])
  have hn:=right_ne_zero_of_mul he
  rw [fiber_mul] at h₁ h₂
  rw [natDegree_mul (left_ne_zero_of_mul he) hn] at h₂
  exact ⟨left_ne_zero_of_mul h₁,fiber_slice hn h₂ (right_ne_zero_of_mul h₁)⟩

theorem Front.pow (hh:Front H) (n:ℕ) : Front (H^n) := by
  rw [Front,natDegree_pow]
  simpa only [fiber, Polynomial.map_pow, pow_mul, mul_comm n] using
    And.intro (pow_ne_zero n hh.1) (pow_dvd_pow_of_dvd hh.2 n)

theorem Front.support (hh:Front H) (he:R≠0) (hd:P∣H^d*C R) :
    px^P.natDegree∣fiber P := by
  by_cases hf:fiber P=0
  · rw [hf]; exact dvd_zero _
  have hu:=FiniteMultiplicity.of_not_isUnit (prime_X (R:=K)).not_unit he
  obtain ⟨v,hv,hv'⟩:=hu.exists_eq_pow_mul_and_not_dvd
  rw [hv,map_mul,map_pow,mul_left_comm] at hd
  have hh₀:¬C px∣P:=mt (fiber_clear P).mp hf
  have hd':P∣H^d*C v :=
    (((prime_C_iff.mpr prime_X).irreducible.isRelPrime_iff_not_dvd.mpr hh₀).symm.pow_right
      ).dvd_of_dvd_mul_left hd
  have hv₀:fiber (C v)≠0:=by
    intro hz
    apply hv'
    rw [X_dvd_iff,←coeff_C_zero (a:=v),←fiber_coeff,hz,coeff_zero]
  have hh₁:=hh.pow d
  have hn:H^d*C v≠0:=by
    intro hz
    exact mul_ne_zero hh₁.1 hv₀ (by rw [←fiber_mul,hz];simp [fiber])
  have ht:Front (H^d*C v) := by
    rw [Front, fiber_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      natDegree_C,add_zero]
    exact ⟨mul_ne_zero hh₁.1 hv₀,dvd_mul_of_dvd_left hh₁.2 _⟩
  exact (ht.part hd').2

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
open Panel
variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}
variable {w:Aster71.Plane.Cramer.Poly k→ℕ}

def Gauge (w:Aster71.Plane.Cramer.Poly k→ℕ) := ∀ {P Q:Aster71.Plane.Cramer.Poly k}, P≠0 → Q≠0 → w (P*Q)=w P+w Q

theorem Gauge.one (h:Gauge w) : w 1=0 := by
  have ht:=h one_ne_zero one_ne_zero
  rw [one_mul] at ht
  omega

theorem Gauge.pow (h:Gauge w) (hp:P≠0) (i:ℕ) : w (P^i)=i*w P := by
  induction i with
  | zero => rw [pow_zero,zero_mul,h.one]
  | succ i ih => rw [pow_succ,h (pow_ne_zero i hp) hp,ih,Nat.succ_mul]

theorem Gauge.sum (h:Gauge w) (I:Finset ℕ) (W:ℕ→Aster71.Plane.Cramer.Poly k) (hn:∀ i,W i≠0) :
    w (∏i∈I,W i)=∑i∈I,w (W i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,h.one]
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,h (hn _) (prod_ne_zero_iff.mpr fun j _=>hn j),ih]

theorem Bands.measure (h:Bands H M A₀ B₀ I₀ W₀) (hw:Gauge w) :
    w H=w A₀+∑i∈I₀,w (W₀ i) ∧ w M=w B₀+∑i∈I₀,i*w (W₀ i) := by
  constructor
  · rw [h.src,hw h.base.root_ne (prod_ne_zero_iff.mpr fun i _=>h.ne i),hw.sum _ _ h.ne]
  have hpow : ∀ i,W₀ i^i≠0:=fun i=>pow_ne_zero _ (h.ne i)
  rw [h.dst,hw h.base.live (prod_ne_zero_iff.mpr fun i _=>hpow i),
    hw.sum _ (fun i=>W₀ i^i) hpow]
  exact congrArg (w B₀ + ·) (sum_congr rfl (fun i _=>hw.pow (h.ne i) i))

theorem Bands.degrees (h:Bands H M A₀ B₀ I₀ W₀) :
    degreeOf 0 H=∑i∈I₀,degreeOf 0 (W₀ i) ∧
    degreeOf 0 M=∑i∈I₀,i*degreeOf 0 (W₀ i) := by
  have hg:Gauge (degreeOf 0:Aster71.Plane.Cramer.Poly k→ℕ):=fun hp hq=>degreeOf_mul_eq hp hq
  simpa [h.left,h.right] using h.measure hg

theorem Bands.costs (h:Bands H M A₀ B₀ I₀ W₀) (N:ℕ) :
    Cramer.altitude N H=Cramer.altitude N A₀+∑i∈I₀,Cramer.altitude N (W₀ i) ∧
    Cramer.altitude N M=Cramer.altitude N B₀+∑i∈I₀,i*Cramer.altitude N (W₀ i) :=
  h.measure (w:=Cramer.altitude N) (fun hp hq=>Cramer.altitude_mul hp hq N)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
open Panel
variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}
variable {a r:k} {m n:ℕ}
local notation "ct" => Cramer.tube

def pulse (a r:k) (P:Aster71.Plane.Cramer.Poly k) : ℕ := if hn:P≠0 then Classical.choose
  (Cramer.tube_order a r hn) else 0

theorem touch_pulse (a r:k) (hn:P≠0) : Touch a r P (pulse a r P) := by
  obtain ⟨i,hi,hi'⟩:=Cramer.tube_order a r hn
  have hv : ∃i, Touch a r P i:=by
    simp only [map_pow] at hi hi'
    exact ⟨i,hi,hi'⟩
  rw [pulse,dif_pos hn]
  have hh:=Classical.choose_spec (Cramer.tube_order a r hn)
  exact ⟨by simpa only [tick,map_pow] using hh.1,by simpa only [tick,map_pow] using hh.2⟩

theorem Touch.unique (h:Touch a r P n) (h':Touch a r P m) : n=m := by
  by_contra he
  rcases lt_or_gt_of_ne he with ha|ha
  · exact h.top ((pow_dvd_pow _ ha).trans h'.low)
  exact h'.top ((pow_dvd_pow _ ha).trans h.low)



theorem Bands.vertical (h:Bands H M A₀ B₀ I₀ W₀) (hh:Solid H) (hm:Solid M)
    (hs:Sheet H M) (a r:k) :
    pulse a r A₀ ≤ 1 ∧ (pulse a r A₀=0 ↔ pulse a r B₀=0) := by
  have ha:=hh.factor hs.root_ne (show A₀∣H by rw [h.src]; exact dvd_mul_right ..)
  have hb:=hm.factor hs.live (show B₀∣M by rw [h.dst]; exact dvd_mul_right ..)
  have e₁:ct a r A₀=A₀:=by rw [ha.sub_zero h.left];simp [Cramer.tube]
  have e₂:ct a r B₀=B₀:=by rw [hb.sub_zero h.right];simp [Cramer.tube]
  have hu:=touch_pulse a r h.base.root_ne
  have hv:=touch_pulse a r h.base.live
  have hp:Prime (tick a) := (prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  have zero_iff {P:Aster71.Plane.Cramer.Poly k} {n:ℕ} (h:Touch a r P n) (he:ct a r P=P) : n=0 ↔ ¬tick a∣P := by
    constructor
    · rintro rfl
      simpa only [he,zero_add,pow_one] using h.top
    intro hn
    by_contra hz
    apply hn
    have hd:=(pow_dvd_pow (tick a) (Nat.one_le_iff_ne_zero.mpr hz)).trans h.low
    simpa only [he,pow_one] using hd
  refine ⟨?_,?_⟩
  · by_contra! hz
    have hd:=(pow_dvd_pow (tick a) hz).trans hu.low
    rw [e₁,pow_two] at hd
    exact hp.not_unit (h.base.free _ hd)
  rw [zero_iff hu e₁,zero_iff hv e₂]
  apply not_congr
  obtain ⟨n,hn⟩:=h.base.roof
  exact ⟨fun hd=>hd.trans h.base.floor,fun hd=>hp.dvd_of_dvd_pow (hd.trans hn)⟩

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
open Panel
variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}
variable {a r:k} {m n:ℕ}
local notation "ct" => Cramer.tube

theorem Bands.cart (h:Bands H M A₀ B₀ I₀ W₀) (hh:Solid H) (hm:Solid M)
    (hs:Sheet H M) :
    Solid A₀ ∧ Solid B₀ ∧ ∀i:ℕ, Solid (W₀ i) :=
  ⟨hh.factor hs.root_ne (show A₀∣H by rw [h.src]; exact dvd_mul_right ..),
   hm.factor hs.live (show B₀∣M by rw [h.dst]; exact dvd_mul_right ..),
   fun i=>hh.factor hs.root_ne (h.part i)⟩

theorem Bands.range (h:Bands H M A₀ B₀ I₀ W₀) (i:ℕ) (hi:i∈I₀) :
    i≤degreeOf 0 M ∧ degreeOf 0 (W₀ i)≤degreeOf 0 H := by
  have he:=h.pos i hi
  rw [h.degrees.1,h.degrees.2]
  refine ⟨?_,single_le_sum (f:=fun j=>degreeOf 0 (W₀ j)) (fun _ _=>Nat.zero_le _) hi⟩
  exact (Nat.le_mul_of_pos_right i he.2).trans
    (single_le_sum (f:=fun j=>j*degreeOf 0 (W₀ j)) (fun _ _=>Nat.zero_le _) hi)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
variable {H:Aster71.Plane.Cramer.Poly k} {a r:k} {m:ℕ}

local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
variable {J:Four k}



end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Cramer
open Polynomial Koala29.Contact.Syl QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {μ : ℕ} {α r : k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "px" => Polynomial.X
local notation "fr" => algebraMap (Salt k) (Frozen k)
local notation "mp" => mapRingHom (mapRingHom (fr))
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def dart (a r:k) : Four k →+* (Salt k)[X][X] :=
  MvPolynomial.eval₂Hom (C.comp (C.comp mc))
    ![C (px+C (mc a)),C px*px+C (C (mc r)),C (C (mx 0)),C (C (mx 1))]

theorem dart_match (a r:k) (A:Four k) :
    mp (dart a r A)=(Cubic.Grid.Arc.spot a r A).comp (C px*px) := by
  have he:(mp).comp (dart a r)=(compRingHom (C px*px)).comp (Cubic.Grid.Arc.spot a r) := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp [dart,Cubic.Grid.Arc.spot,polar,Aster71.Plane.Cramer.incl,moved_cast]
    intro i
    fin_cases i
    · simp [dart,Cubic.Grid.Arc.spot,polar,Aster71.Plane.Cramer.incl,moved_cast]
    · have hx:moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k r) px=px+C (C (Aster71.Plane.Cramer.incl k r)):=by
        rw [moved_def,map_X,taylor_X]
      simp [dart,Cubic.Grid.Arc.spot,polar,hx,add_comp]
      rfl
    · simp [dart,Cubic.Grid.Arc.spot,polar,Aster71.Plane.Cramer.incl,moved_cast]
    · simp [dart,Cubic.Grid.Arc.spot,polar,Aster71.Plane.Cramer.incl,moved_cast]
  exact DFunLike.congr_fun he A

theorem dart_order {A:Four k} (h:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot α r A) μ) :
    (C px)^μ∣dart α r A := by
  have hh:=ordinary_iff.mp h
  rw [zoom,←dart_match,←map_pow,C_dvd_iff_dvd_coeff] at hh
  rw [←map_pow,C_dvd_iff_dvd_coeff]
  intro i
  have hi:=hh i
  change px^μ ∣ ((dart α r A).map (mapRingHom (fr))).coeff i at hi
  rw [coeff_map] at hi
  change px^μ ∣ ((dart α r A).coeff i).map (fr) at hi
  rw [X_pow_dvd_iff] at hi
  rw [X_pow_dvd_iff]
  intro j hj
  have h₀:=hi j hj
  rw [coeff_map] at h₀
  exact IsFractionRing.injective (Salt k) (Frozen k) (h₀.trans (map_zero _).symm)

def dartBack (a:k) : (Salt k)[X][X]→+*Aster71.Plane.Cramer.Poly k :=
  let tick:=mc (px-C a)
  let e:Salt k→+*Aster71.Plane.Cramer.Poly k:=MvPolynomial.eval₂Hom (MvPolynomial.C.comp C) ![mx 2,mx 3]
  eval₂RingHom (eval₂RingHom e tick) (mx 1+tick*mx 0)

theorem dart_end (a r:k) (A:Four k) :
    dartBack a (dart a r A)=tube a r (embed k A) := by
  have he:(dartBack a).comp (dart a r)=(tube a r).comp (embed k) := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp [dartBack,dart,tube,embed]
    intro i
    fin_cases i <;> simp [dartBack,dart,tube,embed] <;> ring
  exact DFunLike.congr_fun he A

theorem ordinary_retreat {A:Four k} (h:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot α r A) μ) :
    mc (px-C α)^μ∣tube α r (embed k A) := by
  have hh:=map_dvd (dartBack α) (dart_order h)
  rw [dart_end,map_pow] at hh
  simpa only [show dartBack α (C px)=mc (px-C α) by simp [dartBack]] using hh

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
open Panel
variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}
variable {a r:k} {m n:ℕ}
local notation "ct" => Cramer.tube
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C

theorem contact_exact {A:Four k} :
    Touch a r (em A) n ↔ ExactAt (Cubic.Grid.Arc.spot a r A) n :=
  ⟨fun h=>⟨ordinary_contact h.low,fun hv=>h.top (ordinary_retreat hv)⟩,
   fun h=>⟨ordinary_retreat h.low,fun hv=>h.high (ordinary_contact hv)⟩⟩

theorem pulse_spot (a r:k) (h:Solid F) (hn:F≠0) :
    ExactAt (Cubic.Grid.Arc.spot a r (rate F 0)) (pulse a r F) := by
  exact contact_exact.mp (by rw [←h.zero_part];exact touch_pulse a r hn)

theorem Horizontal.ceiling (h:Horizontal A) (hp:ExactAt (Cubic.Grid.Arc.spot a r A) n) :
    n≤degreeOf 1 A ∧ (n=degreeOf 1 A→Sharp (Cubic.Grid.Arc.spot a r A) n) := by
  have hv:=h.fiber_ne a r
  refine ⟨(high_bound hv hp.low).trans_eq (spot_degree ..),?_⟩
  intro he
  refine ⟨hp.low,?_⟩
  intro hz
  have hh:px^(n+1)∣fiber (Cubic.Grid.Arc.spot a r A) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i≤n by omega) with h|h
    · exact Polynomial.X_pow_dvd_iff.mp (ordinary_fiber hp.low) i h
    rw [h,fiber_coeff,hz]
  have hl:=Polynomial.natDegree_le_of_dvd hh hv
  rw [Polynomial.natDegree_X_pow] at hl
  exact (Nat.lt_succ_self n).not_ge (hl.trans ((Polynomial.natDegree_map_le ..).trans
    (spot_degree a r A).le) |>.trans he.ge)

theorem Bands.ceiling (h:Bands H M A₀ B₀ I₀ W₀) (hh:Solid H) (hm:Solid M)
    (hs:Sheet H M) (a r:k) (i:ℕ) : pulse a r (W₀ i) ≤ degreeOf 0 (W₀ i) ∧
    (pulse a r (W₀ i)=degreeOf 0 (W₀ i)→Sharp (Cubic.Grid.Arc.spot a r (rate (W₀ i) 0)) (pulse a r (W₀ i))) := by
  obtain ⟨_,hw,_,_,hd⟩:=h.pieces hs hh i
  have hv:=hw.ceiling (pulse_spot a r ((h.cart hh hm hs).2.2 i) (h.ne i))
  rwa [hd] at hv

end Radius
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf weightedTotalDegree degreeOf_mul_eq)
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {ι:Type} {g:k→k[X]} {Γ:Finset k} {I:Finset ι} {site value:ι→k}
section
variable {S T:k→k} {F:Aster71.Plane.Cramer.Poly k} {n:ℕ} {a r:k}
open Jet.Radius
set_option maxHeartbeats 770000
set_option maxRecDepth 9000
theorem Scene.stride (h:Scene Γ g S T I site value F) (hr:Jet.Panel.Ranked F)
    (he:lowerDegree F≤3) (hμ:MvPolynomial.C (Polynomial.X-C a)^n ∣ tube a r F) :
    Stride (Cubic.Grid.Arc.spot a r (lead F)) n := by
  obtain ⟨K,J,U,G,R,s,t,hk,hj,hu,hg,hR,hh,hrY,hrel,h₁,h₂,_⟩ := (ranked_horizontal h hr).form
  have hl:lead F=rate F 2:=by rw [lead,rate,leadingCoeff,veldeg,h.velocity]
  have hf:lead F=G^2*(K*J*R):=by rw [hl,h₂];ring
  have hn:=lead_ne h.prime.ne_zero
  rw [hf] at hn
  have hG:G≠0:=by intro ht;apply hn;rw [ht];ring
  rw [lowerDegree,polar_natDegree,hf,degreeOf_mul_eq (left_ne_zero_of_mul hn)
    (right_ne_zero_of_mul hn),MvPolynomial.degreeOf_pow_eq _ _ _ hG] at he
  obtain ⟨gg,hgg⟩:=sharp_linear (hh.fiber_ne a r) ((spot_degree ..).trans_le (by omega))
  have hjn:K*J≠0:=left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hJn:embed k (K*J)≠0:=by
    intro ht
    have hw:=forward_embed (K*J)
    rw [ht,map_zero] at hw
    exact hjn (Polynomial.C_eq_zero.mp hw.symm)
  have hJJ:=contact_exact.mp (touch_pulse a r hJn)
  letI : CharP (Frozen k) 2130706433 := charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective _
  have htwo:(2:Frozen k)≠0:=by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (Frozen k) 2130706433 2).mp Dp
  have hs:=(contact_factor h.velocity h₁ h₂ hrY hμ).stride hgg hJJ htwo
  rw [baseX_eq _ _ hrY] at hs
  rw [hf,map_mul,map_pow,map_mul]
  convert hs using 1 <;> ring

end
section
variable {S T:k→k} {F:Aster71.Plane.Cramer.Poly k} {n:ℕ} {a r:k} {s:Six.Cost} {μ:ι→ℕ}
section
set_option maxHeartbeats 770000
set_option maxRecDepth 9000
namespace Six

theorem Cost.adapt (h:Scene Γ g S T I site value F) (hr:Jet.Panel.Ranked F)
    (he:lowerDegree F=s.e) (he':s.e≤4)
    (hμ:∀i,MvPolynomial.C (Polynomial.X-C (site i))^(μ i) ∣ tube (site i) (value i) F) :
    ∃ c:ι→ℕ→ℕ, (∀i∈I,s.Line (μ i) (c i)) ∧
      ∃L:Finset ι,L⊆I ∧ 178305≤L.card ∧ TopAccount I L c (altitude 132162 F) s.e := by
  have ht (i:ι) : ∃ c:ℕ→ℕ,s.Line (μ i) c ∧ (∀j,(Polynomial.X:(Frozen k)[X])^(c j) ∣
      (Cubic.Grid.Arc.spot (site i) (value i) (lead F)).coeff j) ∧ Antitone c ∧ (∀j m,c m≤c (j+m)+j) := by
    have hc:=contact_second (α:=site i) (r:=value i) (μ:=μ i) h.velocity (hμ i)
    change Second (Cubic.Grid.Arc.spot (site i) (value i) (lead F)) (Cubic.Grid.Arc.spot (site i) (value i) (rate F 1))
      (Cubic.Grid.Arc.spot (site i) (value i) (rate F 0)) (μ i) at hc
    by_cases hw:s.e=2 ∨ s.e=3
    · obtain ⟨p,hp⟩:=(h.stride hr (by omega) (hμ i)).fee hc
      refine ⟨_,?_,hp,stride_anti _ _,stride_rise _ _⟩
      rw [Line,if_pos hw]
      exact ⟨p,rfl⟩
    refine ⟨fun j=>rise j (μ i),by rw [Line,if_neg hw],hc.coefficient,?_,?_⟩
    · intro i j hij
      simp only [rise]
      split_ifs <;> omega
    intro i j
    simp only [rise]
    split_ifs <;> omega
  choose c hc using ht
  exact ⟨c,fun i _=>(hc i).1,h.top_account he (by omega) (fun i _=>(hc i).2.1)
    (fun i _=>(hc i).2.2.1) (fun i _=>(hc i).2.2.2)⟩

end Six
end
section
open Finset
set_option maxHeartbeats 770000
set_option maxRecDepth 9000
theorem Scene.seven (h:Scene Γ g S T I site value F) (hr:Jet.Panel.Ranked F) :
    7≤weightedTotalDegree total F := by
  by_contra! hn
  have hd:=h.six
  have h₆:weightedTotalDegree total F=6:=by omega
  have he:lowerDegree F≤4:=by have:=lead_weight h.prime.ne_zero h.velocity;omega
  obtain ⟨s,hse,hs⟩:=Six.checks he
  obtain ⟨μ,hμ,hres⟩:=h.costs
  have hu:∀i∈I,μ i≤8:=by
    intro i hi
    exact ((circle_resultant h.prime h.velocity h.sites μ (fun j _=>(hμ j).1)
      132162).2 i hi).trans (by omega)
  obtain ⟨c,hc,L,hl,hh,ht⟩:=Six.Cost.adapt h hr hse.symm (by omega) (fun i=>(hμ i).1)
  have hw:=min_altitude F 132162
  rw [h₆,mul_comm] at hw
  refine Six.Cost.collision hs h.size hl hh hu (Six.Cost.line_bound hs hw hc ht) ?_
  obtain ⟨hD,hB,hL,hsmall,hBD,hcap,_⟩:=hs
  rw [h₆] at hres
  have hq:=hres s.D s.B s.L (s.n*178305) s.n (fun _=>s.n) (fun _ _=>le_rfl)
    hD hB hL hsmall hBD (hcap.trans_le h.count) (by
      intro z hz
      simp only [sum_const,smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))
  rw [sum_const,smul_eq_mul,add_assoc (_*_) (132162*_)] at hq
  exact hq

end
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve.Pulse
open Finset
section
set_option maxHeartbeats 2750000
set_option maxRecDepth 17000
structure Price where
  d:ℕ
  m:ℕ
  D:ℕ
  n:ℕ
  L:ℕ
  roof:ℤ
namespace Price
def K (s:Price):=num (s.D-s.d) (s.m-1) (s.L-2)
def toll (s:Price) (u:ℕ):=toll12 (s.D-s.d) (s.m-1) (s.L-2) (s.n-u)
def full (s:Price):=toll12 s.D s.m s.L s.n
def fixed (s:Price):=(132162:ℤ)*cost (s.D-s.d) (s.m-1) (s.L-2)+
    12*s.n*178305*(num s.D s.m s.L-s.K)
def Good (s:Price) : Prop :=
  1≤ s.m ∧ s.d+2≤ s.n ∧ s.n+s.m≤ s.D+1 ∧ s.n+(s.m-1)≤ s.D-s.d+1 ∧
  s.d≤ s.D ∧ 2≤ s.L ∧ 2*s.m≤ s.D ∧ 2*s.m-2≤ s.D-s.d ∧
  s.D+(s.D+2*s.m)+s.m*s.d+(s.d/2+1)*(2*s.m+(s.L+2*s.m))≤145000 ∧
  0< s.K ∧ 0≤ s.roof ∧
  10*(132162:ℤ)*cost s.D s.m s.L+262144*s.roof + 12*s.K*(20000*s.d) <
    10*s.fixed+12*s.K*110000 ∧
  ∀u:Fin (s.d+3),10*s.full≤10*s.toll u.val+12*s.K*(7*u.val)+s.roof
instance (s:Price) : Decidable s.Good := by unfold Good;infer_instance
end Price

def row : ℕ→Price
  | 2=>⟨2,55,405,300,71765,25391536079280⟩
  | 3=>⟨3,55,386,287,71756,22806409565520⟩
  | 4=>⟨4,95,621,463,47349,64992175355760⟩
  | 5=>⟨5,170,1027,771,46572,305836354166520⟩
  | 6=>⟨6,219,1255,947,34308,430102338090456⟩
  | 7=>⟨7,170,920,698,34727,180444083979360⟩
  | 8=>⟨8,140,713,545,27874,72250634575200⟩
  | 9=>⟨9,95,464,357,28225,21651970813680⟩
  | 10=>⟨10,54,269,206,23753,3586311940224⟩
  | 11=>⟨11,55,274,210,23736,3860128629600⟩
  | _=>⟨12,55,276,211,20305,3369110155200⟩

theorem checks {d:ℕ} (hd:2≤d) (he:d≤12) : ∃s:Price,s.d=d ∧ s.Good := by
  refine ⟨row d,?_⟩
  interval_cases d <;> decide +kernel

end
section
open scoped Classical
variable {k ι κ:Type} [Field k] [CharP k 2130706433] {Γ:Finset ι}
    {g:ι→Polynomial k} {T:ι→k} {I:Finset κ} {site value:κ→k} {G:Aster71.Plane.Cramer.Poly k} {μ:κ→ℕ}
    {s:Price} {H:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
theorem Price.control (hs:s.Good) (hi:I.card≤262144) (hu:∀i∈I,μ i≤ s.d+2)
    (hc:12*(H:ℤ)*s.K+s.fixed+(∑i∈I,s.toll (μ i)) ≤
      132162*cost s.D s.m s.L+I.card*s.full) :
    10*H+20000*s.d<7*(∑i∈I,μ i)+110000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,hr,hcost,hrate⟩:=hs
  have ht:(∑_i∈I,10*s.full) ≤
      ∑i∈I,(10*s.toll (μ i)+12*s.K*(7*(μ i:ℤ))+s.roof):=
    sum_le_sum fun i hi'=>hrate ⟨μ i,by have:=hu i hi';omega⟩
  rw [sum_const,sum_add_distrib,sum_const,sum_add_distrib,nsmul_eq_mul,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at ht
  have hh:=mul_le_mul_of_nonneg_right (show (I.card:ℤ)≤262144 by omega) hr
  apply (Nat.cast_lt (α:=ℤ)).mp
  push_cast
  apply lt_of_mul_lt_mul_left _ (show 0≤12*s.K by omega)
  linear_combination hcost + 10*hc + ht + hh

theorem Price.offer (hs:s.Good) (h:Data Γ g T I site value G s.d 2 2 132162 μ)
    (hi:I.card≤262144) (hu:∀i,μ i≤ s.d+2)
    (hit:∀z∈Γ,178305≤(I.filter fun i=>(g z).eval (site i)=value i).card)
    (hc:Cuts Γ g T G (s.D+(s.D+2*s.m)) (2*s.m) s.L) :
    10*altitude 132162 G+20000*s.d<7*(∑i∈I,μ i)+110000 := by
  refine Price.control hs hi (fun i _=>hu i) ?_
  obtain ⟨hm,hn,hn',hn'',hd,hl,hb,hb',_⟩:=hs
  have hw:Room s.d 2 2 s.D (2*s.m) s.L:=by constructor <;> omega
  have ht:=h.balance hw (show 2*s.m-2=2*(s.m-1) by omega) hc hit
    (fun i _=>(hu i).trans hn) le_rfl hn' hn''
  push_cast at ht
  rw [add_assoc (12*_*_) (132162*_)] at ht
  exact ht

end
end Aster71.Plane.Jet.Sieve.Pulse
end
noncomputable section
namespace Aster71.Plane.Jet
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q F G:Aster71.Plane.Cramer.Poly k}
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k} {μ:α→ℕ} {d:ℕ}
set_option maxHeartbeats 840000
set_option maxRecDepth 9000
end
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
open Panel
open Koala29.Contact.Syl
variable {A B:Four k} {a t:k} {M N W:Aster71.Plane.Cramer.Poly k}
local notation "η" => pderiv (2:Fin 4)

theorem pinned {M N W:Aster71.Plane.Cramer.Poly k} (hm:Solid M) (hn:em (axis A K)≠0)
    (he:em (axis A K)=M*W) (hp:pderiv 2 G=N*W) (hg:degreeOf 2 G=1) :
    Fixed (rate M 0) ∧ M=em (rate M 0) ∧ W=em (rate W 0) ∧
    axis A K=rate M 0*rate W 0 ∧ degreeOf 2 (rate W 0)=0 ∧
    degreeOf 0 W=degreeOf 1 (rate W 0) := by
  obtain ⟨hnn,hw',hd⟩:=eta_load hg hp
  have hf:Fixed (rate M 0):=⟨Nat.eq_zero_of_le_zero ((rate_limit M 0 2 Dp).trans hm.2.1.le),
    Nat.eq_zero_of_le_zero ((rate_limit M 0 3 Dp).trans hm.2.2.le)⟩
  have hwv:degreeOf 1 W=0:=Nat.eq_zero_of_le_zero
    ((degree_dvd (show W∣em (axis A K) by rw [he];exact dvd_mul_left ..) hn 1).trans
      (Cramer.degree_embed (axis A K) 1))
  have hxy:W=em (rate W 0):=by
    apply (Cramer.velocity k).injective
    rw [show Cramer.velocity k (em (rate W 0))=Polynomial.C (rate W 0) from Cramer.forward_embed _]
    exact Polynomial.eq_C_of_natDegree_eq_zero ((veldeg W).trans hwv)
  have hf':axis A K=rate M 0*rate W 0 := by
    have he':=Cramer.forward_embed (axis A K)
    change Cramer.velocity k (em (axis A K))=Polynomial.C (axis A K) at he'
    rw [he,map_mul,show Cramer.velocity k M=Polynomial.C (rate M 0) from
      Polynomial.eq_C_of_natDegree_eq_zero ((veldeg M).trans hm.1)] at he'
    have hg:=congrArg (fun p:Polynomial (Four k) => p.coeff 0) he'
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_C_zero,rate] using hg.symm
  have hlv:axis A K≠0:=fun he => hn (by rw [he,map_zero])
  have hl':rate M 0*rate W 0≠0:=hf' ▸ hlv
  have hw₂:degreeOf 2 (pderiv 2 G)≤0 :=by
    refine degreeOf_le_iff.mpr fun i hi => ?_
    have hh:i+Finsupp.single 2 1∈G.support := by
      by_contra hn
      apply mem_support_iff.mp hi
      simp [coeff_pderiv,notMem_support_iff.mp hn]
    have h':=monomial_le_degreeOf 2 hh
    simpa [hg] using h'
  rw [hp] at hw₂
  have h₂:= (degree_dvd (dvd_mul_left W N) (mul_ne_zero hnn hw') 2).trans hw₂
  refine ⟨hf,hm.zero_part,hxy,hf',Nat.eq_zero_of_le_zero ((rate_limit W 0 2 Dp).trans h₂),
    le_antisymm ?_ (rate_limit W 0 1 Dp)⟩
  exact (congrArg (degreeOf 0) hxy).trans_le (Cramer.degree_embed (rate W 0) 0)

theorem support_small (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (ha:Horizontal A) (ha':A∣D) (hb:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hr:IsRelPrime U V) (hk:Tag.Pure K)
    (h₁:rate F 1=K*(D*U)) (h₂:rate F 2=K*(D*V))
    (hm:Solid M) (hn:Solid N) (hw:Aster71.Plane.Jet.Radius.Cleared W) (he:em (axis (rate F 0) K)=M*W)
    (hN:η G=N*W) (hl:Balance (em (D*V)) (M*W) G)
    {E L O:Aster71.Plane.Cramer.Poly k} (hc:Partition N M (lin (em (D*U)) (em (D*V))) E L O)
    (hf:weightedTotalDegree Cramer.total F≤16) (had:degreeOf 1 A≤3) :
    em A∣E ∨ ∀a b:k, ∃j:ℕ, Sharp (Cubic.Grid.Arc.spot a b A) j := by
  have hd:=hb.mul hv
  have hB:=hb.mul hu
  have hh:=scene_drift h p hd hB hk h₁ h₂ hm hw he hN
  have h₀:=axis_live h hd hB h₁ h₂
  rw [he] at h₀
  have hx:=left_ne_zero_of_mul h₀
  have he':=hl.support hN (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) hh
    (right_ne_zero_of_mul h₀) (solid_embed hd) hw hm hn
  refine hc.low_ground hr (eta_load p.linear hN).1 he'.1 (solid_embed hd)
    (right_ne_zero_of_mul h₀) ?_ ha had ha'
  have hdy:=small_factor (show D*V∣rate F 2 by rw [h₂]; exact dvd_mul_left ..) h.rate_ne 1
  have hyy:=rate_limit F 2 1 Dp
  have hy:degreeOf 0 F≤16:=by
    refine degreeOf_le_iff.mpr fun i hi=>?_
    have hq:=(le_weightedTotalDegree Cramer.total hi).trans hf
    simp [Cramer.total_eq] at hq
    omega
  exact lt_of_le_of_lt ((Cramer.degree_embed (D*V) 0).trans
    (hdy.trans (hyy.trans hy))) Dp

end Radius
end
end Aster71.Plane.Jet
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
namespace Radius
open Panel
open Koala29.Contact.Syl
variable {A B:Four k} {a t:k} {M N W:Aster71.Plane.Cramer.Poly k}
local notation "η" => pderiv (2:Fin 4)

structure Oriented (F G:Aster71.Plane.Cramer.Poly k) : Prop where
  form : ∃ (K J U L R:Four k) (M N W:Aster71.Plane.Cramer.Poly k) (H:Four k) (a t:k),
    Tag.Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed L ∧ Fixed R ∧ Horizontal L ∧ degreeOf 1 R=0 ∧
    IsRelPrime U (L*R) ∧ lift a t K≠0 ∧
    rate F 1=K*(L*J*U) ∧ rate F 2=K*(L*J*(L*R)) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Aster71.Plane.Jet.Radius.Cleared W ∧
    N∣2*M*em (L*J*(L*R)) ∧ W∣kick G ∧
    Balance (em (L*J*(L*R))) (M*W) G ∧
    H≠0 ∧ stem (rate W 0)=L*R*H ∧ degreeOf 1 H+degreeOf 1 (L*R)+2≤2*degreeOf 0 W ∧
    N≠0 ∧ W≠0 ∧ degreeOf 0 N+degreeOf 0 W+1≤weightedTotalDegree total G ∧
    invariant U (L*R) (rate W 0) (pderiv 3 (rate W 0)) ∧
    (full_axis K a t → ∃C₁:Four k,C₁≠0 ∧ grove (rate W 0)=(L*R)^3*C₁ ∧
      degreeOf 1 C₁+3*degreeOf 1 (L*R)+6≤3*degreeOf 0 W) ∧
    (∀a b:k, tick a∣ray a b W → tick a∣ray a b (em (L*R)) ∧ tick a∣ray a b (em U)) ∧
    Central U (L*R) (centerPoly (rate F 0) K (L*J) U (L*R)) ∧
    LastAxis U (L*R) (centerPoly (rate F 0) K (L*J) U (L*R)) ∧
    Fixed (rate M 0) ∧ M=em (rate M 0) ∧ W=em (rate W 0) ∧
    axis (rate F 0) K=rate M 0*rate W 0 ∧ degreeOf 2 (rate W 0)=0 ∧
    degreeOf 0 W=degreeOf 1 (rate W 0) ∧
    (∃J₀:Four k,Fixed J₀ ∧ J₀≠0 ∧ invariant U (L*R) J₀ (rate M 0 * rate W 0)) ∧
    ∃ A B C₀:Aster71.Plane.Cramer.Poly k,Partition N M (lin (em (L*J*U)) (em (L*J*(L*R)))) A B C₀ ∧
    (degreeOf 1 L≤3 → em L∣A ∨ ∀a b:k, ∃j:ℕ, Sharp (Cubic.Grid.Arc.spot a b L) j)

theorem scene_oriented (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (ht:degreeOf 3 G=2) (hr:Ranked F)
    (hF:weightedTotalDegree Cramer.total F≤16) (hG:weightedTotalDegree total G≤13) : Oriented F G := by
  obtain ⟨K,J,U,L,R,s,t,hk,hj,hu,hl,hR,horiz,hRy,hrp,h₁,h₂,hc,hf,hkl,hp⟩:=(ranked_horizontal h hr).form
  have hd:=hl.mul hj
  have hv:=hl.mul hR
  have hB:=hd.mul hu
  have hD:=hd.mul hv
  have hB':=h₁.trans (mul_assoc ..)
  have hD':=h₂.trans (mul_assoc ..)
  have hlv:=axis_live h hD hB hB' hD'
  obtain ⟨Z₁,hz,hn,he⟩:=scene_lever h p hh ht hD hB hk hB' hD'
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Aster71.Plane.Cramer.Poly k)≠0:=by
    rw [←map_ofNat C 2,←map_ofNat Polynomial.C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₂k)
  obtain ⟨M,N,W,hM,hN,hm,hn',hw,hs⟩:=shared (by rw [mul_assoc];exact mul_ne_zero h₂p hlv)
    (solid_embed hD) hz he
  have hvn:K*(L*J)*(L*R)≠0:=h₂ ▸ h.rate_ne
  have hK:Aster71.Plane.Cubic.Grid.Arc.Short K:=multiplicative_width
    (show K*((L*J)*(L*R))≠0 by rw [←mul_assoc];exact hvn)
    (show Aster71.Plane.Cubic.Grid.Arc.Short (K*((L*J)*(L*R))) by rw [←hD'];exact h.bounds.short 2)
  obtain ⟨C₀,h₀,hC,hI⟩:=stationary (h.bounds.short 0).2 hK.2 hk hd hu hv
    (right_ne_zero_of_mul hvn) hc hf hp
  have ha:W∣em (axis (rate F 0) K):=by rw [hM];exact dvd_mul_left ..
  have hb:W∣η G:=by rw [hN];exact dvd_mul_left ..
  obtain ⟨H,hH,hS,hW⟩:=stem_bound (h.bounds.short 0) hK hk hkl hp hd hu hv
    (right_ne_zero_of_mul hvn) hrp hc hf hm hM
  obtain ⟨hNn,hWn,hdeg⟩:=eta_load p.linear hN
  obtain ⟨hInv,hFull⟩:=grove_bound (h.bounds.short 0) hK hk hkl hp hd hu hv
    (right_ne_zero_of_mul hvn) hrp hc hf hm hM
  have hres:=scene_residual h p hD hB hk hkl hB' hD' hm hw hM hN hn'
  obtain ⟨hfm,hme,hwe,hax,hw₂,hweq⟩:=pinned hm (left_ne_zero_of_mul hlv) hM hN p.linear
  change invariant U (L*R) C₀ (axis (rate F 0) K) at hI
  rw [hax] at hI
  have hI' := hI
  rw [←hax] at hI
  have hbal : Balance (em (L*J*(L*R))) (M*W) G := by
    rw [←hM]
    exact scene_balance h p hh hD hB hk hB' hD'
  obtain ⟨A,B,C₁,hpart⟩:=hres
  refine ⟨K,J,U,L,R,M,N,W,H,s,t,hk,hj,hu,hl,hR,horiz,hRy,hrp,hkl,hB',hD',hM,hN,hm,hn',hw,
    ⟨Z₁,hs.trans (mul_comm ..)⟩,?_,?_,hH,hS,hW,hNn,hWn,hdeg,hInv,hFull,fun a b=>passenger hu hv hk h₀ hC hI
      (h.rate_x hF 0) hm hw (left_ne_zero_of_mul hlv) hM hN p.linear hG,hc,hf,hfm,hme,hwe,hax,hw₂,hweq,
    ⟨C₀,h₀,hC,hI'⟩,A,B,C₁,hpart,support_small h p horiz (dvd_mul_right ..) hd hu hv hrp hk
      hB' hD' hm hn' hw hM hN hbal hpart hF⟩
  · exact scene_kick h p hh ht hD hB hk hB' hD' hw ha hb (advect h₀ hC hI hw ha _)
  exact hbal
end Radius
end Aster71.Plane.Jet
end
