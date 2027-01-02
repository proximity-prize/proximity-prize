import ProximityPrize.SubmissionLower.JoinBound20
import ProximityPrize.SubmissionLower.OverlapBasis
import ProximityPrize.SubmissionLower.LegacyPart183
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
abbrev a6N:=RatFunc L
abbrev Law:=MvPolynomial (Fin 4) a6N
def jetDegree:Law→ℕ:=weightedTotalDegree ![1,1,0,0]
def awu(H:Polynomial K):a6N:=algebraMap (Polynomial L) a6N (a7X H)
def seed(z:K):a6N:=RatFunc.C (algebraMap K L z)
def point(g:a5j)(z:K):Fin 4→a6N:=
 ![awu (g z),awu (Polynomial.derivative (g z)),seed z,seed (σ z)]
theorem sjt:Function.Injective awu:=by
 intro f g h
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact RatFunc.algebraMap_injective L h
theorem npV:Function.Injective seed:=by
 intro x y h
 exact(algebraMap K L).injective (RatFunc.C.injective h)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
structure Input(r:I→K) (g:a5j) (t:Finset K) (B V:Polynomial K)
  (F:a5j)(a:ℕ)(w:K):Prop extends Chord r g t B V F a w where
 akt:∀z∈t,178363≤(marks r (g z)).card
 lower:a+980≤B.natDegree
 upper:B.natDegree≤a+5433
theorem Input.nuT(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (g z).natDegree≤136504:=by
 have h₀:=h.degree z hz
 have h₁:=h.upper
 omega
theorem Input.sjr(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (a7X (g z)).map (frobenius L K1.p)=a7X (g z):=by
 rw[←a6C.lGk]
 exact congrArg a7X (h.fixed z hz)
theorem Input.sjz(h:Input r g t B V F a w):
  Set.InjOn (fun z=>point g z 0) t:=by
 intro x hx y hy he
 exact h.inj hx hy (sjt he)
def sju(x b:ℕ):=(6*(9*b+1)*(2*x-1)+b-1)/b+4
def sjx(x A b:ℕ):ℕ:=
 sju x b^3*b*A*(A+b)+2130706433*(A+b)*(2*b+1) +
  10^12+8*200200^2*x*b
inductive Fee:ℕ→ℕ→ℕ→ℕ→ Prop
| cubic {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤18):
  Fee x a b (397*10^12)
| cubic20 {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤20):
  Fee x a b (401*10^12)
| cubic30 {x a b:ℕ} (hx:x≤3) (ha:a≤750) (hb:b≤30):
  Fee x a b (1055*10^12)
| quartic {a b:ℕ} (ha:a≤500) (hb:b≤5):
  Fee 4 a b (1476*10^12)
| quartic20 {a b:ℕ} (ha:a≤500) (hb:b≤20):
  Fee 4 a b (9737*10^12)
| quartic30 {a b:ℕ} (ha:a≤750) (hb:b≤30):
  Fee 4 a b (23663*10^12)
| uneven {x a b A B:ℕ} (hx:3≤x) (hX:x≤6) (ha:a≤A)
  (hA:A≤30000)(hb:b≤B)(hB:B≤30)(hne:B<a):
  Fee x a b (sjx x A B)
def a6y(g:a5j)(Γ:Finset K)(H:Law):Prop:=
 ∀z∈Γ,eval (point g z) H=0
def gjw:Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K} {F:a5j}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{N:ℕ},
  Input r g t B V F a w→Γ⊆t→Irreducible H→degreeOf 1 H=1 →
  0<degreeOf 2 H→0<degreeOf 3 H →
  Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N→a6y g Γ H→Γ.card≤N
end
/- QuartzNodes -/
section
open Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def kbQ(r:I→K)(g:a5j)(Γ:Finset K)(e:ℕ):Prop:=
 ∀i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card≤e ∨
  (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card≤e
theorem Input.sjs(h:Input r g t B V F a w)
  {z y:K}(hz:z∈t)(hy:y∈t)(hne:z≠y):
  41859≤(marks r (g z) \ marks r (g y)).card:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (h.inj hz hy he))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 have hdeg:=hp.trans ((Polynomial.natDegree_sub_le ..).trans
  (max_le (h.nuT hz) (h.nuT hy)))
 have ha:=h.akt z hz
 have hs:=card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
 omega
theorem sjq(r:I→K)(g:a5j)(Γ:Finset K):
  ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card =
   ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
    (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card:=by
 let s (i:I) (z:K):Prop:=Polynomial.eval (P1.node i) (g z)=r i
 have hs (z y:K):(marks r (g z) \ marks r (g y)).card =
   ∑i:I,if s i z∧ ¬ s i y then 1 else 0:=by
  rw[←card_filter]
  exact congrArg Finset.card (by ext i;simp only[marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
 simp_rw [hs]
 conv_lhs=>
  enter [2,z]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 have hm (z:K):(∑y∈Γ,if s i z∧ ¬ s i y then 1 else 0) =
   if s i z then (Γ.filter fun y=> ¬ s i y).card else 0:=by
  by_cases h:s i z
  · simp only[h,true_and,↓reduceIte,←card_filter]
  · simp[h]
 simp_rw [hm]
 rw[sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.sjp(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}
  (he:2*e≤Γ.card)(hd:kbQ r g Γ e):
  41859*(Γ.card*(Γ.card-1))≤262144*(e*(Γ.card-e)):=by
 have hlo:41859*(Γ.card*(Γ.card-1)) ≤
   ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card:=by
  calc
   _= ∑z∈Γ, ∑_y∈Γ.erase z,41859:=by
    have h1:∀z∈Γ, ∑_y∈Γ.erase z,41859=(Γ.card-1)*41859:=by
     intro z hz
     rw[sum_const,card_erase_of_mem hz,smul_eq_mul]
    rw[sum_congr rfl h1,sum_const,smul_eq_mul]
    ring
   _≤_:=by
    refine sum_le_sum fun z hz=> ?_
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
    refine sum_le_sum fun y hy=> ?_
    exact h.sjs (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
 rw[sjq] at hlo
 have hhi: ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
   (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card ≤
   262144*(e*(Γ.card-e)):=by
  calc
   _≤ ∑_:I,e*(Γ.card-e):=by
    refine sum_le_sum fun i _=> ?_
    let c:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card
    let d:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card
    have hsum:c+d=Γ.card:=card_filter_add_card_filter_not _
    have hquad:∀x y:ℕ,x+y=Γ.card→x≤e→x*y≤e*(Γ.card-e):=by
     intro x y hxy hxe
     have hy:y=Γ.card-x:=by omega
     rw[hy]
     zify [show x≤Γ.card by omega,show e≤Γ.card by omega]
     nlinarith
    rcases hd i with h1|h2
    · exact hquad c d hsum h1
    · rw[mul_comm]
      exact hquad d c (by omega) h2
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 exact hlo.trans hhi
theorem Input.npP(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}(he:1≤e)
  (hd:kbQ r g Γ e):Γ.card<7*e:=by
 by_contra! abw
 have hcmp:7*e*(Γ.card-e)≤Γ.card*(Γ.card-1):=Nat.mul_le_mul abw (by omega)
 have hpos:0<e*(Γ.card-e):=Nat.mul_pos he (by omega)
 have hval:=(Nat.mul_le_mul_left 41859 hcmp).trans (h.sjp hΓ (by omega) hd)
 rw[mul_assoc 7] at hval
 omega
end
/- QuartzPacket -/
section
open Polynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
namespace Curve
open dRo.dTh (bb9 dVZ bdH)
open dZX.dZY (hasse2)
open bd8.dTf (dTg)
open bd8.gfi (gf9)
structure Model where
 word:I→K
 gfZ:ℤ
 shift:K
def Model.label(M:Model)(z:K):=z-M.shift
structure sjm where
 support:Finset I
 lGs:178363≤ support.card
structure bF7(M:Model) (S:Polynomial K) where
 bad:sjm
 ggZ:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ
 gg0:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure Family(M:Model) (Γ:Finset K) where
 scalar:a5j
 aqL:∀z∈Γ,bF7 M (scalar z)
 distinct:Set.InjOn scalar Γ
def model(r:I→K)(h:ℕ):Model:=⟨r,h,0⟩
def npK(h:Input r g t B V F a w):Family (model r (B.natDegree-a)) t where
 scalar:=g
 aqL z hz:=
  { bad:=⟨marks r (g z),h.akt z hz⟩
    ggZ:=by
     right
     have h₀:=h.degree z hz
     have h₁:=h.lower
     simp only[model]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 }
 distinct:=h.inj
structure ggT where
 first:Bool
 second:Bool
def full:ggT:=⟨true,true⟩
def first:ggT:=⟨true,false⟩
def value:ggT:=⟨false,false⟩
def Admissible(keep:ggT)(L0:dTg):Prop:=
 (keep.first=true∨L0.2.1=0)∧(keep.second=true∨L0.2.2.1=0)
def gg1(keep:ggT)(M:Model){Γ:Finset K}
  (F:Family M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def mge(M:Model){Γ:Finset K}(F:Family M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem r5J(keep:ggT)(M:Model)
  {Γ:Finset K}(F:Family M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (gg1 keep M F γ) (gf9 a b d t idx) =
   MvPolynomial.aeval (mge M F γ) (gf9 a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[gg1,mge,gf9,bd8.gfi.k1f,h₁,h₂]
end Curve
end
end ghP
end
/- QuartzZero -/
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace ghP.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open ge2 ge3 ge0 gfs
open mAa (mAZ)
open mzm
open dRo.dTh (bdH dVZ)
open bd8.dTf (dTg gfj gfl)
open bd8.dTh (ge8)
lemma r5Y {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136504)
    (d0b : P1.I → L) (hnode_inj : Function.Injective d0b)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178363 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (d0b i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (d0b i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (d0b i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (d0b i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41859 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136504 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136504 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image d0b ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (d0b i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (d0b i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image d0b).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136504 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178363 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (d0b i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 41859 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41859 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41859 = (N - 1) * 41859 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41859 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41859 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41859 * (7 * a * (N - a)) = 293013 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem r5Q
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5433)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178363 (131071+M.gfZ.toNat) L0 C)
  (hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (ge4 L (ge1 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (a7X (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.myF;simp[gfj];omega
 have hpoleY_le:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤ mzX hC:=fun v=>by
  rw[lyB hYk_ne v,mzX,mz0]
  have hm:=(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  mzV hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.k1V _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>a7X (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136504:=fun γ hγ=>by
  dsimp only[s_of,a7X]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 let d0b:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178363≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.aqL γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,a7X,d0b,wordL]
   rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
  exact le_trans B.lGs (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←gfD hC];exact hv_z γ hγ
  rcases mAZ (ge1.ggg C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (d0b i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  r5Y Γ_C s_of hs_inj hs_deg d0b hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end ghP.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
namespace ghP.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open bd8.dTh (ge8 dTi ge9 myN)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma gfG{E₁ E₂:Type*} [Field E₁][Field E₂](f:E₁ →+* E₂):
  Function.Injective f:=fun a b h=>by
 by_contra hne
 have h1:=congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
 rw[map_mul,map_sub,map_one,h,sub_self,zero_mul] at h1
 exact zero_ne_one h1
lemma ggU{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)
  (pt:Fin 4→dVZ)
  (hpt_vanish:∀f∈C,MvPolynomial.aeval pt f=0)
  (zL:L)(hpt3:pt 3=algebraMap (Polynomial L) dVZ (Polynomial.C zL)):
  ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
   v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ∧
   (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
   (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
    (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p)))<1):=by
 let ev:bdH →+* dVZ:=(MvPolynomial.aeval pt).toRingHom
 have hev_congr:∀p q:bdH,gfC hC p=gfC hC q→ev p=ev q:=fun p q hEq=>by
  have hsub:p-q∈C:=by
   rw[←mzS hC,RingHom.mem_ker,map_sub,hEq,sub_self]
  have h0:ev (p-q)=0:=hpt_vanish (p-q) hsub
  rw[map_sub] at h0
  exact sub_eq_zero.mp h0
 let A:Subring (ge4 L (ge1 C hC)):=(gfC hC).range
 let φ_pt:A →+* dVZ:=
  { toFun:=fun x=>ev x.2.choose
    map_one':=by
     have hEq:gfC hC (1:A).2.choose=gfC hC 1:=by
      rw[(1:A).2.choose_spec,map_one];rfl
     rw[hev_congr _ 1 hEq,map_one]
    map_mul':=fun x y=>by
     have hEq:gfC hC (x*y).2.choose=gfC hC (x.2.choose*y.2.choose):=by
      rw[(x*y).2.choose_spec,map_mul,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_mul]
    map_zero':=by
     have hEq:gfC hC (0:A).2.choose=gfC hC 0:=by
      rw[(0:A).2.choose_spec,map_zero];rfl
     rw[hev_congr _ 0 hEq,map_zero]
    map_add':=fun x y=>by
     have hEq:gfC hC (x+y).2.choose=gfC hC (x.2.choose+y.2.choose):=by
      rw[(x+y).2.choose_spec,map_add,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_add] }
 have hφ_eval:∀p:bdH,φ_pt ⟨gfC hC p,⟨p,rfl⟩⟩=ev p:=fun p=>
  hev_congr _ p (⟨p,rfl⟩:∃q,gfC hC q=gfC hC p).choose_spec
 let I:Ideal A:=RingHom.ker φ_pt
 have hI_ne_top:I≠ ⊤ := fun htop=>by
  have h1:(1:A)∈I:=by rw[htop];trivial
  rw[RingHom.mem_ker,map_one] at h1
  exact one_ne_zero h1
 obtain⟨V,hA_le_V,hI_nonunits⟩:=
  Ideal.image_subset_nonunits_valuationSubring (K:=ge4 L (ge1 C hC)) I hI_ne_top
 have hPoly4_V:∀p:bdH,gfC hC p∈V:=fun p=>hA_le_V ⟨p,rfl⟩
 have hRF_V:∀r:RatFunc L,algebraMap (RatFunc L) (ge4 L (ge1 C hC)) r∈V:=
  fun r=>by
   have hEq:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) r =
     gfC hC (MvPolynomial.C (gft.symm r)):=by
    rw[mzv,AlgEquiv.apply_symm_apply]
   rw[hEq];exact hPoly4_V _
 have hsub_nonunits:∀p:bdH,
   gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p))∈V.nonunits:=fun p=>by
  let q:bdH:=p-MvPolynomial.C (MvPolynomial.aeval pt p)
  have hq_eq:gfC hC q =
    gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p)):=by
   dsimp only[q];rw[map_sub,mzv]
  rw[←hq_eq]
  refine hI_nonunits ⟨⟨gfC hC q,⟨q,rfl⟩⟩, ?_,rfl⟩
  show φ_pt ⟨gfC hC q,⟨q,rfl⟩⟩=0
  rw[hφ_eval q]
  change MvPolynomial.aeval pt (p-MvPolynomial.C (MvPolynomial.aeval pt p))=0
  rw[map_sub,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
 have hbase_zL:gft (pt 3)=RatFunc.C zL:=by
  rw[hpt3,gfu];rfl
 have hz_nonunits:
   algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
   algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)∈V.nonunits:=by
  have h:=hsub_nonunits (MvPolynomial.X (3:Fin 4))
  rwa[gfD hC,MvPolynomial.aeval_X,hbase_zL] at h
 have hz_diff_ne:
   algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
   algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)≠0:=by
  have hrew:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL) =
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X-RatFunc.C (RatFunc.C zL)):=by
   rw[map_sub];congr 1
  rw[hrew]
  refine(map_ne_zero_iff _
   (gfG (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))))).mpr ?_
  rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
  exact(map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
   (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
 have hV_ne_top:V≠ ⊤ := fun htop=>by
  have hlt1:V.valuation (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))<1:=hz_nonunits
  have hinvV:(algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))⁻¹∈V:=by
   rw[htop];trivial
  have hinv_le1:V.valuation
    (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))⁻¹≤1:=
   V.valuation_le_one ⟨_,hinvV⟩
  have hmul:=mul_le_mul' (le_refl (V.valuation
   (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)))) hinv_le1
  rw[←map_mul,mul_inv_cancel₀ hz_diff_ne,map_one,mul_one] at hmul
  exact not_le_of_gt hlt1 hmul
 obtain⟨P,hP_eq,_⟩:=
  gfq.lal (C:=RatFunc L)
   (L:=ge4 L (ge1 C hC)) V hRF_V hV_ne_top
 cases hP_case:P with
 | inr w=>
  exfalso
  have hz_in_V:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X:RatFunc (RatFunc L))∈V:=by
   rw[←gfD hC];exact hPoly4_V (MvPolynomial.X 3)
  rw[←hP_eq,hP_case,Valuation.mem_valuationSubring_iff] at hz_in_V
  have hX0:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X:RatFunc (RatFunc L))≠0:=
   (map_ne_zero_iff _
    (gfG (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))))).mpr
    RatFunc.X_ne_zero
  have hp:=congr_arg (fun D:Divisor (RatFunc L) (ge4 L (ge1 C hC))=>D (Sum.inr w))
   (lyA (F:=RatFunc L) (K:=ge4 L (ge1 C hC)))
  rw[lyB hX0,k3C] at hp
  have hram:=Place.ramificationIdx_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w)
  change 1≤w.asIdeal.ramificationIdx (k1y (RatFunc L)) at hram
  have hord_neg:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w)
    (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X)<0:=by omega
  rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w) hX0,
   ←WithZero.exp_zero,WithZero.exp_le_exp] at hz_in_V
  omega
 | inl v=>
  rw[hP_case] at hP_eq
  have hval_le_iff:
    ∀x:ge4 L (ge1 C hC),v.valuation (ge4 L (ge1 C hC)) x≤1↔x∈V:=
   fun x=>by rw[←hP_eq];exact(Valuation.mem_valuationSubring_iff _ x).symm
  have hval_lt_of_nonunits:∀x:ge4 L (ge1 C hC),
    x∈V.nonunits→v.valuation (ge4 L (ge1 C hC)) x<1:=fun x hx=>by
   have hxV:x∈V:=V.nonunits_subset hx
   have hle:v.valuation (ge4 L (ge1 C hC)) x≤1:=(hval_le_iff x).mpr hxV
   refine lt_of_le_of_ne hle fun heq=> ?_
   have hx0:x≠0:=fun h0=>by rw[h0,map_zero] at heq;exact zero_ne_one heq
   have hinvV:x⁻¹∈V:=(hval_le_iff x⁻¹).mp (by rw[map_inv₀,heq,inv_one])
   have hlt1:V.valuation x<1:=hx
   have hinv_le1:V.valuation x⁻¹≤1:=V.valuation_le_one ⟨x⁻¹,hinvV⟩
   have hmul:=mul_le_mul' (le_refl (V.valuation x)) hinv_le1
   rw[←map_mul,mul_inv_cancel₀ hx0,map_one,mul_one] at hmul
   exact not_le_of_gt hlt1 hmul
  have hunder:v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]):=by
   have hirr:Irreducible (Polynomial.X-Polynomial.C (RatFunc.C zL):(RatFunc L)[X]):=
    Polynomial.irreducible_X_sub_C (RatFunc.C zL)
   have hmax:(Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:
     Set (RatFunc L)[X])).IsMaximal:=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
   have hmem:Polynomial.X-Polynomial.C (RatFunc.C zL)∈v.asIdeal.under (RatFunc L)[X]:=by
    rw[Ideal.mem_comap, ←v.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
      (K:=ge4 L (ge1 C hC))]
    change v.valuation (ge4 L (ge1 C hC))
     (algebraMap (gfb (RatFunc L) (ge4 L (ge1 C hC))) (ge4 L (ge1 C hC))
      (algebraMap (RatFunc L)[X] (gfb (RatFunc L) (ge4 L (ge1 C hC)))
       (Polynomial.X-Polynomial.C (RatFunc.C zL))))<1
    rw[←IsScalarTower.algebraMap_apply (RatFunc L)[X]
     (gfb (RatFunc L) (ge4 L (ge1 C hC))) (ge4 L (ge1 C hC)),map_sub]
    have hXeq:algebraMap (RatFunc L)[X] (ge4 L (ge1 C hC)) Polynomial.X =
      algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X:=by
     rw[IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
      (ge4 L (ge1 C hC))]
     rfl
    have hCeq:
      algebraMap (RatFunc L)[X] (ge4 L (ge1 C hC)) (Polynomial.C (RatFunc.C zL)) =
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL):=
     (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
      (ge4 L (ge1 C hC)) (RatFunc.C zL)).symm
    rw[hXeq,hCeq]
    exact hval_lt_of_nonunits _ hz_nonunits
   have hle:Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ≤
     v.asIdeal.under (RatFunc L)[X]:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
   have hne_top:v.asIdeal.under (RatFunc L)[X]≠ ⊤ := fun htop=>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
     (show(1:gfb (RatFunc L) (ge4 L (ge1 C hC)))∈v.asIdeal from by
      have h1:(1:(RatFunc L)[X])∈v.asIdeal.under (RatFunc L)[X]:=by
       rw[htop];trivial
      simpa using h1) isUnit_one)
   exact(hmax.eq_of_le hne_top hle).symm
  exact⟨v,hunder,fun p=>(hval_le_iff _).mpr (hPoly4_V p),
   fun p=>hval_lt_of_nonunits _ (hsub_nonunits p)⟩
lemma toFX_aeval_Xk{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K'](p:Polynomial L):
  toFX L K' (Polynomial.aeval (R:=L) (Xk L K') p) =
   algebraMap (RatFunc L) (ge4 L K') (algebraMap (Polynomial L) (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  congr 1
  · rw[IsScalarTower.algebraMap_apply L (k74 L) K'];rfl
lemma gf6{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K']
  [FiniteDimensional (k74 L) K'][Algebra.IsSeparable (k74 L) K']
  (S:k6J L K')(hnoX:lgd S (Xk L K'))
  (D:{ D:S.toProjModel.gfg // ge6 S D })
  (x:K')(p:Polynomial L)
  (hx_le:Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D) (toFX L K' x)≤1)
  (hlt:Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D)
   (toFX L K' x-algebraMap (RatFunc L) (ge4 L K') (algebraMap L[X] (RatFunc L) p))<1):
  ∃(hxD:x∈D.1.1) (hXD:Xk L K'∈D.1.1),
   IsLocalRing.residue D.1.1 ⟨x,hxD⟩ =
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p:=by
 have hxD:x∈D.1.1:=by
  have hsub:=liY S hnoX D
  have hm:x∈k69 D.1.1:=by rw[hsub];exact hx_le
  exact hm
 have hXD:Xk L K'∈D.1.1:=by
  have h:=D.2 (RatFunc.X:RatFunc L)
  rwa[lix] at h
 refine⟨hxD,hXD, ?_⟩
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have haeval_val:(Polynomial.aeval (R:=L) aX p).1=Polynomial.aeval (R:=L) (Xk L K') p:=
  (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
 have hdiff_in_D:x-Polynomial.aeval (R:=L) (Xk L K') p∈D.1.1:=by
  rw[←haeval_val];exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
 have hdiff_max:
   (⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)∈IsLocalRing.maximalIdeal D.1.1:=by
  by_cases h0:x-Polynomial.aeval (R:=L) (Xk L K') p=0
  · have hsub0:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)=0:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=0;rw[haeval_val];exact h0)
    rw[hsub0];exact(IsLocalRing.maximalIdeal D.1.1).zero_mem
  · have hord_pos:0<S.k7P D.1 (x-Polynomial.aeval (R:=L) (Xk L K') p):=by
     rw[gfK S hnoX D]
     have hfx0:toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p)≠0:=
      (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
     have hlt':Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D)
       (toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p))<1:=by
      rw[map_sub,toFX_aeval_Xk];exact hlt
     rw[Place.ggk (RatFunc L) (ge4 L K') _ hfx0,
      ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt'
     omega
    have hmem_m:=((k67 D.1.1 h0).mp hord_pos).2
    have hEq_sub:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1) =
      ⟨x-Polynomial.aeval (R:=L) (Xk L K') p,hdiff_in_D⟩:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=_;rw[haeval_val])
    rwa[hEq_sub]
 rw[←sub_eq_zero]
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 rw[hres_aeval p, ←map_sub]
 exact(IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max
lemma gf5{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K']
  [FiniteDimensional (k74 L) K'][Algebra.IsSeparable (k74 L) K']
  (S:k6J L K')
  (D:{ D:S.toProjModel.gfg // ge6 S D })
  (p:Polynomial L)(hp:p≠0)(hXD:Xk L K'∈D.1.1):
  Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p≠0:=by
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p
 have hr0:r≠0:=(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
 have hmem_r:liv L K' r∈D.1.1:=D.2 r
 have hmem_rinv:liv L K' r⁻¹∈D.1.1:=D.2 r⁻¹
 have hprod:(⟨liv L K' r,hmem_r⟩:D.1.1)*⟨liv L K' r⁻¹,hmem_rinv⟩=1:=by
  apply Subtype.ext
  change liv L K' r*liv L K' r⁻¹=1
  rw[←map_mul,mul_inv_cancel₀ hr0,map_one]
 have hres_ne:IsLocalRing.residue D.1.1 ⟨liv L K' r,hmem_r⟩≠0:=fun h0=>by
  have h1:=congr_arg (IsLocalRing.residue D.1.1) hprod
  rw[map_mul,map_one,h0,zero_mul] at h1
  exact zero_ne_one h1
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 have haeval_eq:Polynomial.aeval (R:=L) aX p=⟨liv L K' r,hmem_r⟩:=by
  apply Subtype.ext
  change D.1.1.val (Polynomial.aeval (R:=L) aX p)=liv L K' (algebraMap L[X] (RatFunc L) p)
  rw[←Polynomial.aeval_algHom_apply D.1.1.val aX p,liy]
  rfl
 rw[hres_aeval p,haeval_eq]
 exact hres_ne
def rcq{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C):Finset (ge1 C hC):=
 (((gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
  fun m=>ge1.gfI C hC (MvPolynomial.monomial m (1:dVZ))).filter (· ≠ 0)
lemma rcj{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){x:ge1 C hC}(hx:x∈rcq hC):
  ∃e∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   x=ge1.gfI C hC (MvPolynomial.monomial e (1:dVZ)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he,hEq.symm⟩
lemma rcs{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   (((rcq hC).image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←mz6 hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:ge1.gfI C hC (MvPolynomial.monomial (bcS m) (1:dVZ))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨bcS m, ?_,rfl⟩,hm0⟩
   refine(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
   simpa[gfj,gfk,bcS] using hm
lemma r5K(keep:ggT)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  {T k:ℕ}{L0:dTg}{C:Ideal bdH}(hC:ge8 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
    (gfz (RatFunc L) (ge4 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=by
 dsimp only
 let S_fin:=rcq hC
 have hS_rr_FX:((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
   Set (ge4 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):
    Set (ge4 L (ge1 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=rcj hC hx
  exact mzU hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L,ge4.finrank_eq]
  exact ge1.ggg C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,lar,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,lar,rcs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) →
   ge4 L (ge1 C hC):=
  fun i=>(e_b i:ge4 L (ge1 C hC))
 have hs_exp:∀i, ∃e∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   s i=gfC hC (MvPolynomial.monomial e (1:dVZ)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (ge1 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=rcj hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=lx4.lyu (RatFunc L) (ge4 L (ge1 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤ mzX hC (Sum.inl (v_of γ)):=mz2 hC _ _
   by_cases hΔ0:mzX hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨gft
        (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzMobile -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
abbrev rb1(L0:dTg) (Q:Finset bdH):Prop:=
 Submodule.span dVZ (Q:Set bdH) =
  Submodule.span dVZ ((fun m=>MvPolynomial.monomial m (1:dVZ)) ''
   bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma rb1.one{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q):
  (1:bdH)∈Submodule.span dVZ (Q:Set bdH):=by
 rw[h]
 refine Submodule.subset_span ⟨0, ?_, ?_⟩
 · simp[bd8.gfi.gfj]
 · exact(congr_fun (MvPolynomial.monomial_zero' (R:=dVZ) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)
lemma rb1.rck{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q)
  (x:Fin 4→dVZ):
  ∃P∈Q,MvPolynomial.aeval x P≠0:=by
 by_contra! h0
 have hh:MvPolynomial.aeval x (1:bdH)=0:=by
  refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval x p=0)
   (fun p hp=>h0 p hp) (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c p _ hp=>by rw[map_smul,hp,smul_zero]) h.one
 exact one_ne_zero ((map_one _).symm.trans hh)
lemma rb1.ahE{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q)
  (htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ)(γ:K)
  (P:bdH)(hP:P∈Q):
  MvPolynomial.aeval (gg1 keep M F γ) P=MvPolynomial.aeval (mge M F γ) P:=by
 have hm:P∈Submodule.span dVZ (Q:Set bdH):=Submodule.subset_span hP
 rw[h,←ggb (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (gg1 keep M F γ) p =
  MvPolynomial.aeval (mge M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=gfN.mp hidx
 exact r5J keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩
lemma rb1.r5O{L0:dTg}{Q:Finset bdH}
  {E Γ₀:Type*} [Field E][Algebra dVZ E][LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀)(hv_const:∀c:dVZ,c≠0→v (algebraMap dVZ E c)=1)
  (φ:bdH →ₐ[dVZ] E)(h:rb1 L0 Q):
  Q.sup (fun p=>v (φ p)) =
   ((bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
    (fun m=>MvPolynomial.monomial m (1:dVZ))).sup (fun p=>v (φ p)):=by
 apply bd8.gfi.k1o v hv_const φ
 rw[h,Finset.coe_image,Set.Finite.coe_toFinset]
theorem r5N{h:ℕ}
  {d0b wordL:Fin (2^18)→ L}(hnode:Function.Injective d0b)
  {L0:dTg}(htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.aqL γ (hs hγ)).bad.support
   178363≤S.card∧ ∀i∈S,(a7X (F.scalar γ)).eval (d0b i)=wordL i):
  ∃Q:Finset bdH,rb1 L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤dTi 178363 (131071+h) L0 ∧
    MvPolynomial.aeval (gg1 keep M F γ) p=algebraMap L[X] dVZ (g*q):=by
 let A (γ:K):Finset (Fin 262144):=
  if hγ:γ∈Γ_C then (F.aqL γ (hs hγ)).bad.support else ∅
 have ha (γ:K) (hγ:γ∈Γ_C):178363≤(A γ).card:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).1
 have hv:Set.InjOn (fun γ=>a7X (F.scalar γ)) Γ_C:=by
  intro x hx y hy e
  exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
   (algebraMap K L).injective e)
 have he' (γ:K) (hγ:γ∈Γ_C):
   ∀i∈A γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).2
 obtain⟨Q,hQ,huse⟩:=bd8.gfi.Compression.balanced
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[rb1.ahE (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
def rcG{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)(Q:Finset bdH):Finset (ge1 C hC):=
 ((Q).image (ge1.gfI C hC)).filter (· ≠ 0)
lemma rcH{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)(Q:Finset bdH){x:ge1 C hC}
  (hx:x∈rcG hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma rcI{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  (rcG hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,ge1.gfI C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:ge1.gfI C hC p∈rcG hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:bdH)∈Submodule.span dVZ (Q:Set bdH):=
  rb1.one amJ
 have h1_zero:ge1.gfI C hC (1:bdH)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>ge1.gfI C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma rct{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin:=rcG hC Q
  let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=
   (rcI hC amJ).image _
  gfQ (RatFunc L) (ge4 L (ge1 C hC))
   (S_fin.image (toFX L (ge1 C hC))) hne=mzX hC:=by
 dsimp only
 let S_fin:=rcG hC Q
 have hneS:S_fin.Nonempty:=rcI hC amJ
 let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=hneS.image _
 let:Algebra dVZ (ge4 L (ge1 C hC)):=
  ((algebraMap (RatFunc L) (ge4 L (ge1 C hC))).comp gft.toRingHom).toAlgebra
 let φ:bdH →ₐ[dVZ] ge4 L (ge1 C hC):=
  { toRingHom:=gfC hC
    commutes':=fun r=>mzv hC r }
 ext v
 have hv_const:∀c:dVZ,c≠0 →
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
    (algebraMap dVZ (ge4 L (ge1 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
   (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c))=1
  exact Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v
   ((map_ne_zero_iff gft gft.injective).mpr hc)
 have hsup_eq:=rb1.r5O
  (Place.val (RatFunc L) (ge4 L (ge1 C hC)) v) hv_const φ amJ
 let dL:ℤ:=gfQ (RatFunc L) (ge4 L (ge1 C hC))
  (S_fin.image (toFX L (ge1 C hC))) hne v
 let dR:ℤ:=mzX hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:ge1.gfI C hC p=0
    · have hev0:gfC hC p=0:=by
       change toFX L (ge1 C hC) (ge1.gfI C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:gfC hC p∈S_fin.image (toFX L (ge1 C hC)):=
       Finset.mem_image.mpr ⟨ge1.gfI C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:gfC hC p≠0:=
       (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hp0
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=rcH hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:gfC hC p≠0:=
     (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p):=hy_eq
    rw[hdL_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
     (gfC hC q)) hp_poly
 have hRHS:((bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:dVZ))).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_sh:=(bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
    have hm_bz:m∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
     ⟨hm_sh.2.2.2.2,hm_sh.2.2.1,hm_sh.2.1,hm_sh.2.2.2.1,hm_sh.1⟩
    exact mzU hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ) ∈
        (bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:dVZ)):=
       Finset.mem_image.mpr ⟨0,
        (bd8.gfi.k1p _ _ _ _ _).mem_toFinset.mpr
         (by simp[bd8.gfi.gfj]),rfl⟩
      have h1:Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ)))=1:=by
       have:gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) h0_mem
    · have hnn:0≤dR:=mz2 hC _ v
      have hpos:0<(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[mzX,mz0] at hd0 hnn;omega
      have hneM:(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty:=
       ⟨0,(gfl _ _ _ _ _).mem_toFinset.mpr (ggl _ _ _ _ _)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)))).toNat =
        (gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
          (gfC hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:gfC hC (MvPolynomial.monomial m (1:dVZ))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[mzX,mz0, ←hm_eq];omega
      have hm_bz:=(gfl _ _ _ _ _).mem_toFinset.mp hm_fin
      have hm_sh:m∈bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
       ⟨hm_bz.2.2.2.2,hm_bz.2.2.1,hm_bz.2.1,hm_bz.2.2.2.1,hm_bz.1⟩
      have hmem_img:MvPolynomial.monomial m (1:dVZ) ∈
        (bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:dVZ)):=
       Finset.mem_image.mpr ⟨m,
        (bd8.gfi.k1p _ _ _ _ _).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma r5L{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←mz6 hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:bcS m∈bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have h1:=hm.1;have h2:=hm.2.1;have h3:=hm.2.2.1;have h4:=hm.2.2.2
  refine⟨?_, ?_, ?_, ?_, ?_⟩<;>simp[bcS]
  · exact h4
  · exact h2
  · exact h1
  · exact h3
 have hmem_span:MvPolynomial.monomial (bcS m) (1:dVZ) ∈
   Submodule.span dVZ (Q:Set bdH):=by
  rw[amJ]
  exact Submodule.subset_span ⟨bcS m,hm_sh,rfl⟩
 change gfC hC (MvPolynomial.monomial (bcS m) (1:dVZ))∈_
 refine Submodule.span_induction
  (p:=fun q _=>gfC hC q∈Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,mzv]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (gft c)
   have hsm:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c) *
     gfC hC q=cRF•gfC hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:ge1.gfI C hC q=0
 · change toFX L (ge1 C hC) (ge1.gfI C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨ge1.gfI C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma r5M{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
 let eXZ:ge4 L (ge1 C hC) ≃+* ge5 L (ge1 C hC):=RingEquiv.refl (ge1 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))):=by
  rw[r5L hC amJ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    k74.k8k L (lg9 L ((k74.k8k L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:ge1 C hC:=(toFX L (ge1 C hC)).symm z
    let r0:k74 L:=(k74.k8k L).symm r
    have hr':(k74.k8k L).symm r'=lg9 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (k74 L) (ge1 C hC) r0*zK =
     algebraMap (k74 L) (ge1 C hC) (lg9 L ((k74.k8k L).symm r'))*zK
    rw[hr',lhc]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma rcJ{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
  let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=
   (rcI hC amJ).image _
  let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
   (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
 have hneS:(rcG hC Q).Nonempty:=rcI hC amJ
 let S_Z:Finset (ge5 L (ge1 C hC)):=S_fin_sw.image (toFX L (gfr L (ge1 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=rcH hC Q hm₀
 let y₀:ge5 L (ge1 C hC):=toFX L (gfr L (ge1 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr (rcH hC Q hm)
 let S_div:Finset (ge5 L (ge1 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:ge5 L (ge1 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=lw0 (RatFunc L) (ge5 L (ge1 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+k3D (RatFunc L) (ge5 L (ge1 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,lxj,k3E _ _ hy₀_ne v,
   lw1]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y +
     Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (ge5 L (ge1 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))) hΔ_shift
  rw[Divisor.deg_add,k1X (RatFunc L) (ge5 L (ge1 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[lw1]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.k1V (RatFunc L) (ge5 L (ge1 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (ge5 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':Set (ge5 L (ge1 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.k4j (RatFunc L) (ge5 L (ge1 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[lw1]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (ge5 L (ge1 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (ge5 L (ge1 C hC))):=by
   rw[r5M hC amJ];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (ge5 L (ge1 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (ge5 L (ge1 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge5 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L]
  change ringChar L=0∨Module.finrank (k74 L) (gfr L (ge1 C hC))<ringChar L
  rw[(gfr.finrank_eq L (ge1 C hC)).2]
  exact ge1.ggg C hC
 have hG_le:=lx4.lyb
  (RatFunc L) (ge5 L (ge1 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end
end ghP.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace ghP.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open bd8.dTh (ge8 dTi ge9 myN)
lemma r5U(keep:ggT)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5433)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178363 (131071+M.gfZ.toNat) L0 C)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (gg1 keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.gfZ.toNat
  let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  mzV hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 let d0b:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[a7X,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.aqL γ (hΓ_sub hγ)).bad.support
   178363≤S_γ.card∧ ∀i∈S_γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  intro γ hγ
  refine⟨(F.aqL γ (hΓ_sub hγ)).bad.lGs,fun i hi=> ?_⟩
  dsimp only[a7X,d0b,wordL]
  rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
 · obtain⟨Q,amJ,hB_factor⟩:=r5N (h:=M.gfZ.toNat)
    hnode_inj hC.myG.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=rcG hC Q
   have hne_S:S_fin.Nonempty:=rcI hC amJ
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>rcH hC Q hm
   have hmiss_bound:=r5K keep M F hC Γ_C v_of hv_under hv_le hv_lt
   obtain⟨hb0_nn,hG_le⟩:=rcJ hC amJ
   let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
   let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
   let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
    (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
   let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
   have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
    Int.toNat_of_nonneg hb0_nn
   let Γ_rat:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
   let Γ_miss:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
   have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
    Finset.card_filter_add_card_filter_not _
   obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
    gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
   have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
    rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
   have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
    rw[hRB_eq];exact hG_pos
   have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
    rw[gfR S hnoX S_fin hne_S,
     rct hC amJ,ha_cast]
   have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
    rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
   have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
    rw[hRB_eq,hb0_cast];exact hG_le
   have hmiss_S:2*(Γ_miss.card:ℤ) +
     inter S (gfB S) (gfo.gf0 S)≤2*(a:ℤ):=by
    rw[hRA_eq,ha_cast];exact hmiss_bound
   let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
   have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
    have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
   let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
    (gfJ S hnoX).symm (Sum.inl (v_of γ))
   let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
   have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
     (Finset.mem_filter.mp hγ).2
    constructor
    · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
      have hfx_eq:
        toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
        gfC hC (MvPolynomial.X (3:Fin 4)) -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
       rw[map_sub,gfD hC];rfl
      rw[hfx_eq]
      have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
      have h3:gft
        (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
        RatFunc.C (z_of γ):=by
       rw[MvPolynomial.aeval_X]
       change gft
        (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
       rw[gfu];rfl
      rw[h3] at hlt
      have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
        algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
       rw[gfD hC]
       have hrew:
         algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
          (RatFunc.X:RatFunc (RatFunc L)) -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
         algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
          (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
        rw[map_sub];congr 1
       rw[hrew]
       refine(map_ne_zero_iff _
        (gfG (algebraMap (RatFunc (RatFunc L))
         (ge4 L (ge1 C hC))))).mpr ?_
       rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
       exact(map_ne_zero_iff _
        (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
        (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
       ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
      omega
    · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
       Equiv.apply_symm_apply,hdeg1];rfl
   have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
     (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
     (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
      q.natDegree≤dTi 178363 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=rb1.rck amJ (gg1 keep M F γ)
      obtain⟨q,_,hev_eq⟩:=factors P_idx hidx
      let p:=g*q
      have hp_ne:p≠0:=by
       intro h0
       apply hp'
       exact hev_eq.trans ((congrArg (algebraMap L[X] dVZ) h0).trans (map_zero _))
      let m₀:ge1 C hC:=ge1.gfI C hC P_idx
      have hm₀_ne:m₀≠0:=by
       intro h0
       have hmemC:P_idx∈C:=by
        rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
       have hev0:MvPolynomial.aeval (gg1 keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
       rw[hev_eq] at hev0
       exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
      have hm₀_S:m₀∈S_fin:=
       Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
      have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
        (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
       rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
      have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
        (gfJ S hnoX (C_pair γ))
        (toFX L (ge1 C hC) m₀ -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
       rw[Equiv.apply_symm_apply]
       have h:=hv_lt γ hγC P_idx
       rw[hev_eq,gfu] at h
       exact h
      obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
      refine⟨m₀,hm₀_S,hm₀C, ?_⟩
      rw[hres]
      exact gf5 S (C_pair γ) p hp_ne hXC
    ·
     intro m hm
     obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
     obtain⟨q,hq_deg,hev_eq⟩:=factors P_idx hP_poly
     have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
       (gfJ S hnoX (C_pair γ))
       (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
      rw[Equiv.apply_symm_apply]
      exact hv_le γ hγC P_idx
     have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
       (gfJ S hnoX (C_pair γ))
       (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
        algebraMap (RatFunc L) (ge4 L (ge1 C hC))
         (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
      rw[Equiv.apply_symm_apply]
      have h:=hv_lt γ hγC P_idx
      rw[hev_eq,gfu] at h
      exact h
     obtain⟨hmC,hXC,hres⟩:=
      gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
     exact⟨q,hmC,hXC,hq_deg,hres⟩
   have hp_pos:0<ringChar L:=by rw[gf7];decide
   have heps_char:1000*dTi 178363 k_deg L0<129*ringChar L:=by
    rw[gf7];exact hC.eps_pos
   have hcore:=lxf hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (dTi 178363 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,gf7] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem npA(keep:ggT):
 ∀(M:Model) {Γ:Finset K}
  (F:Family M Γ),
  0≤M.gfZ→M.gfZ≤5433 →
  ∀(L0:dTg) (C:Ideal bdH),
   (Admissible keep L0) →
   ge8 178363 (131071+M.gfZ.toNat) L0 C →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (gg1 keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (ge9 178363 (131071+M.gfZ.toNat) L0:ℚ)*gfy C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
 by_cases hΓ_empty:Γ_C= ∅
 · rw[hΓ_empty,Finset.card_empty,mul_zero,Nat.cast_zero]
   have hdeg_nn:(0:ℚ)≤gfy C L0:=by
    rw[mzs hC]
    have:=mzV hC
    exact_mod_cast (show(0:ℤ)≤_ by omega)
   exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):=
  fun γ hγ=>ggU hC (gg1 keep M F γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) rfl
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
  have:=mzV hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
    (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:gft
       (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X]
      change gft
       (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[gfu];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:gft
       (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change gft
       (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
      exact gfu _
     rw[h0] at h;exact h
    have h89:=r5Q M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact r5U keep M F hoh_lo hoh_hi hC hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[mzs hC]
 have hK:=myN 178363 k_deg L0 hC.eps_pos
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(ge9 178363 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end ghP.Curve
/- QuartzBridge -/
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (ge8 dTi ge9)
open bd8.dTf (dTg gfy)
open geU (gft gfu)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def ggX(keep:ggT)(g:a5j)(z:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (g z)
 ![ι sL,if keep.first then ι sL.derivative else 0,
  if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
  ι (Polynomial.C (algebraMap K L z))]
theorem npL(h:Input r g t B V F a w)(keep:ggT)(z:K):
  gg1 keep _ (npK h) z=ggX keep g z:=by
 simp only[gg1,npK,model,Model.label,sub_zero]
 rfl
theorem r5T(keep:ggT)(g:a5j):
  Function.Injective (fun z=>ggX keep g z 3):=by
 intro x y h
 apply(algebraMap K L).injective
 apply Polynomial.C_injective
 exact IsFractionRing.injective (Polynomial L) dVZ h
theorem qqQ(h:Input r g t B V F a w)(keep:ggT):
  Set.InjOn (fun z=>ggX keep g z 0) t:=by
 intro x hx y hy hxy
 apply h.inj hx hy
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact IsFractionRing.injective (Polynomial L) dVZ hxy
theorem npx{T k T' k':ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)
  (heps:1000*dTi T' k' L0<129*bb9):
  ge8 T' k' L0 C:=
 ⟨hC.isPrime,hC.myG,hC.myF,heps,hC.myJ,hC.myI,hC.myK,
  hC.deg_pos,hC.myH,hC.myL⟩
theorem r5R{k:ℕ}{L0:dTg}(heps:1000*dTi 178363 k L0<129*bb9):
  1000*dTi 179108 k L0<129*bb9:=by
 exact heps
theorem m6q{T k k':ℕ}{L0:dTg}(hk:k≤k'):
  dTi T k L0≤dTi T k' L0:=by
 unfold dTi
 exact Nat.add_le_add (Nat.add_le_add_right
  (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk _)) _) (Nat.mul_le_mul_right _ hk)
theorem mWI{T k:ℕ}{L0:dTg}(hlam:dTi T k L0≤18720360):
  1000*dTi T k L0<129*bb9∧ge9 T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold ge9
 dsimp only
 apply max_le le_rfl
 set a:=129*bb9-1000*dTi T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 omega
theorem np9{d k:ℕ}(hd:d≤700)(hk:k≤136504):
  1000*dTi 178363 k (d,0,0,0)<129*bb9 ∧
  ge9 178363 k (d,0,0,0)≤89000:=by
 apply mWI
 apply(m6q hk).trans
 change 15146*(d-0)+235368+136504*0≤18720360
 omega
end Curve
open Curve
theorem Input.myL(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hC:ge8 178363 (131071+(B.natDegree-a)) L0 C)
  (hv:∀z∈Γ, ∀f∈C,eval (ggX keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (ge9 178363 (131071+(B.natDegree-a)) L0:ℚ)*gfy C L0:=by
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).gfZ:=by simp[model]
 have ht:(model r (B.natDegree-a)).gfZ≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 have hc:=npA keep _ (npK h) hs ht L0 C hk
 rw[hm] at hc
 refine hc hC Γ hΓ ?_
 intro z hz f hf
 rw[npL]
 exact hv z hz f hf
end ghP
end
namespace ghP.aae
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
/- QuartzCensus -/
section
structure Core(C:Ideal bdH):Prop where
 isPrime:C.IsPrime
 myJ:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 myI:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 myK:Module.Finite gdz (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)
 myH:Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)<bb9
def gdA(C:Ideal bdH)(S:Set (Fin 3 →₀ ℕ)):Prop:=
 Submodule.span gdz ((fun m=>Ideal.Quotient.mk (C.map toPoly3Z)
  (MvPolynomial.monomial m (1:gdz))) '' S)= ⊤
def Rectangle(d a:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0≤d∧m 1≤a∧m 2=0}
def Slice(s:dTg):Set (Fin 3 →₀ ℕ):=
 gfk s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness(C:Ideal bdH) (D:ℕ):=
 ge8 0 0 (D,D,D,2*D) C
def m6A(g:a5j)(z:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 ![ι (a7X (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
  ι (Polynomial.C (algebraMap K L z))]
def m6b(C:Ideal bdH)(i:Fin 4)(n:ℕ):Prop:=
 ∀D (hC:Witness C D),Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
  (mzY hC ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ)))≤(n:ℤ)
end
/- QuartzWitness -/
section
open geU (myW myV)
variable{C:Ideal bdH}{P J:Ideal Poly3Z}
lemma Core.prime(h:Core C):(C.map toPoly3Z).IsPrime:=by
 let:Algebra bdH Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=myV
 have hdisj:Disjoint (myW:Set bdH) (C:Set bdH):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hm
  exact h.myJ f hf hm
 exact IsLocalization.isPrime_of_isPrime_disjoint myW Poly3Z C h.isPrime hdisj
lemma r5S{R:Type} [Field R]{P:Ideal (MvPolynomial (Fin 3) R)}(h:P.IsPrime)
  (hi:∀i:Fin 3,IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))):
  P.IsMaximal:=by
 let _:P.IsPrime:=h
 let _:IsDomain (MvPolynomial (Fin 3) R ⧸ P):=Ideal.Quotient.isDomain _
 have ha:Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P):=by
  constructor
  intro x
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a=>
   change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
   exact isIntegral_algebraMap
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f i hf=>rw[map_mul];exact hf.mul (hi i)
 have hinj:Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)):=RingHom.injective _
 have hf:IsField (MvPolynomial (Fin 3) R ⧸ P):=
  (Algebra.IsIntegral.isField_iff_isField (R:=R) (S:=MvPolynomial (Fin 3) R ⧸ P) hinj).mp
   (Field.toIsField R)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma r5V(P:Ideal Poly3Z)(i:Fin 3)(f:Polynomial gdz):
  Polynomial.aeval (MvPolynomial.X i) f∈P↔
   Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f=0:=by
 rw[←Ideal.Quotient.eq_zero_iff_mem]
 exact Iff.of_eq (congrArg (fun x=>x=0)
  (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ gdz P) (MvPolynomial.X i) f).symm)
lemma Core.relations(h:Core C):
  ∃R:Fin 3→ Poly3Z,(Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z):=by
 let I:=C.map toPoly3Z
 have hi:I.IsPrime:=h.prime
 let _:Module.Finite gdz (Poly3Z ⧸ I):=h.myK
 have ha:Algebra.IsIntegral gdz (Poly3Z ⧸ I):=Algebra.IsIntegral.of_finite gdz _
 have hc (i:Fin 3):∃f:Polynomial gdz,f.Monic ∧
   Polynomial.aeval (MvPolynomial.X i) f∈I:=by
  obtain⟨f,hf,he⟩:=ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
  exact⟨f,hf,(r5V I i f).mpr he⟩
 choose f hf hmem using hc
 let R:Fin 3→ Poly3Z:=fun i=>Polynomial.aeval (MvPolynomial.X i) (f i)
 have hs:Ideal.span {R 0,R 1,R 2}≤I:=by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl)
  · exact hmem _
  · exact hmem _
  · exact hmem _
 refine⟨R,⟨hi,hs⟩,?_⟩
 intro J hJ hJI
 have hm:J.IsMaximal:=by
  refine r5S hJ.1 fun i=>⟨f i,hf i,(r5V J i _).mp ?_⟩
  apply hJ.2
  exact Ideal.subset_span (show R i∈({R 0,R 1,R 2}:Set Poly3Z) by fin_cases i<;>simp)
 exact(hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness(h:Core C):∃D,Witness C D:=by
 obtain⟨R,hr⟩:=h.relations
 let B:=Finset.univ.sup fun i=>(R i).support.sup fun d=>d 0+d 1+d 2
 let D:=3*B+1
 let cap:dTg:=(B,B,B,2*B)
 refine⟨D,h.isPrime,?_,?_,?_,h.myJ,h.myI,h.myK,h.deg_pos,h.myH,
  fun _=>cap,R,?_,?_,?_,?_,?_,?_,hr⟩
 · simp only[geX];omega
 · unfold D;omega
 · simp[dTi,bb9]
 · intro i;simp only[geX,cap];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · intro i d hd
   have hb:d 0+d 1+d 2≤B:=
    le_trans (Finset.le_sup (f:=fun d:Fin 3 →₀ ℕ=>d 0+d 1+d 2) hd)
     (Finset.le_sup (f:=fun i=>(R i).support.sup fun d=>d 0+d 1+d 2) (Finset.mem_univ i))
   change d 2≤B∧d 1+d 2≤B∧d 1+2*d 2≤2*B∧d 0+d 1+d 2≤B
   omega
end
end
end ghP.aae
/- QuartzAtlas -/
namespace ghP.aae
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
open geU (toPoly3Z_monomial_embed3 my8 my6)
structure aj0 where
 support:Set (Fin 4 →₀ ℕ)
 finite:support.Finite
 zero:0∈support
 value:Finsupp.single 0 1∈support
namespace aj0
variable(W:aj0){C:Ideal bdH}{D:ℕ}
instance:Finite W.support:=W.finite.to_subtype
def front:Set (Fin 3 →₀ ℕ):={m | bcS m∈W.support}
def aFk:Finset bdH:=W.finite.toFinset.image
 (fun m=>MvPolynomial.monomial m (1:dVZ))
def gdG(Q:Finset bdH):Prop:=
 Submodule.span dVZ (Q:Set bdH) =
  Submodule.span dVZ (W.aFk:Set bdH)
theorem r5X{m:Fin 4 →₀ ℕ}(hm:m∈W.support):
  MvPolynomial.monomial m (1:dVZ)∈W.aFk:=
 Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem{Q:Finset bdH}(he:W.gdG Q):
  (1:bdH)∈Submodule.span dVZ (Q:Set bdH):=by
 rw[he]
 exact Submodule.subset_span (by simpa using W.r5X W.zero)
theorem r5W(hC:Witness C D)(hspan_ratZ:gdA C W.front):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>gfs.toFX L (ge1 C hC)
    (ge1.gfI C hC (MvPolynomial.monomial (bcS m) 1))) ''
     W.front)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=mzP hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite gdz (Poly3Z ⧸ C.map toPoly3Z):=hC.myK
 unfold gdA at hspan_ratZ
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  ge1.toQuotEquiv C hC ((gfs.toFX L (ge1 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span gdz
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:gdz))) ''
    W.front):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>gfs.toFX L (ge1 C hC)
      (ge1.gfI C hC (MvPolynomial.monomial (bcS m) 1))) ''
       W.front))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change gfs.toFX L (ge1 C hC)
     (ge1.gfI C hC (MvPolynomial.monomial (bcS α) 1)) =
    gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:gdz))))
   congr 1
   rw[ge1.mzD,toPoly3Z_monomial_embed3];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm (r•y)) =
     (my8 r) •
      gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change gfs.toFX L (ge1 C hC)
      (algebraMap gdz (ge1 C hC) r*(ge1.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (my8 r) *
      gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap gdz (ge1 C hC) r =
     algebraMap gdz (ge1 C hC) (my6.symm (my6 r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
def pole(hC:Witness C D):Divisor (RatFunc L) (ge4 L (ge1 C hC)):=
 mzY hC W.support
def weight(hC:Witness C D):ℤ:=
 Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)
end aj0
end
end ghP.aae
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzEnvelope -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
def agu
  (hC:Witness C D)(Q:Finset bdH):Finset (ge1 C hC):=
 ((Q).image (ge1.gfI C hC)).filter (· ≠ 0)
lemma gfV
  (hC:Witness C D)(Q:Finset bdH){x:ge1 C hC}
  (hx:x∈agu hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma gfW
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  (agu hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,ge1.gfI C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:ge1.gfI C hC p∈agu hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:bdH)∈Submodule.span dVZ (Q:Set bdH):=
  W.one_mem amJ
 have h1_zero:ge1.gfI C hC (1:bdH)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>ge1.gfI C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma gfX
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin:=agu hC Q
  let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=
   (gfW W hC amJ).image _
  gfQ (RatFunc L) (ge4 L (ge1 C hC))
   (S_fin.image (toFX L (ge1 C hC))) hne=W.pole hC:=by
 dsimp only
 let S_fin:=agu hC Q
 have hneS:S_fin.Nonempty:=gfW W hC amJ
 let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=hneS.image _
 let:Algebra dVZ (ge4 L (ge1 C hC)):=
  ((algebraMap (RatFunc L) (ge4 L (ge1 C hC))).comp gft.toRingHom).toAlgebra
 let φ:bdH →ₐ[dVZ] ge4 L (ge1 C hC):=
  { toRingHom:=gfC hC
    commutes':=fun r=>mzv hC r }
 ext v
 have hv_const:∀c:dVZ,c≠0 →
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
    (algebraMap dVZ (ge4 L (ge1 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
   (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c))=1
  exact Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v
   ((map_ne_zero_iff gft gft.injective).mpr hc)
 have hsup_eq:=bd8.gfi.k1o
  (Place.val (RatFunc L) (ge4 L (ge1 C hC)) v) hv_const φ
  (A:=Q) (B:=W.aFk) amJ
 let dL:ℤ:=gfQ (RatFunc L) (ge4 L (ge1 C hC))
  (S_fin.image (toFX L (ge1 C hC))) hne v
 let dR:ℤ:=W.pole hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:ge1.gfI C hC p=0
    · have hev0:gfC hC p=0:=by
       change toFX L (ge1 C hC) (ge1.gfI C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:gfC hC p∈S_fin.image (toFX L (ge1 C hC)):=
       Finset.mem_image.mpr ⟨ge1.gfI C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:gfC hC p≠0:=
       (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hp0
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=gfV hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:gfC hC p≠0:=
     (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p):=hy_eq
    rw[hdL_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
     (gfC hC q)) hp_poly
 have hRHS:((W.finite).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:dVZ))).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_bz:=W.finite.mem_toFinset.mp hm
    exact mzU hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ) ∈
        (W.finite).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:dVZ)):=
       Finset.mem_image.mpr ⟨0,
         (W.finite.mem_toFinset.mpr W.zero),rfl⟩
      have h1:Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ)))=1:=by
       have:gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) h0_mem
    · have hnn:0≤dR:=mz2 hC _ v
      have hpos:0<(W.finite).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[aj0.pole,mz0] at hd0 hnn;omega
      have hneM:(W.finite).toFinset.Nonempty:=
       ⟨0,(W.finite).mem_toFinset.mpr (W.zero)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (W.finite).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)))).toNat =
        (W.finite).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
          (gfC hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:gfC hC (MvPolynomial.monomial m (1:dVZ))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[aj0.pole,mz0, ←hm_eq];omega
      have hm_bz:=(W.finite).mem_toFinset.mp hm_fin
      have hm_sh:m∈W.support:=hm_bz
      have hmem_img:MvPolynomial.monomial m (1:dVZ) ∈
        (W.finite).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:dVZ)):=
       Finset.mem_image.mpr ⟨m,
        (W.finite).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma r6c(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.r5W hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:bcS m∈W.support:=hm
 have hmem_span:MvPolynomial.monomial (bcS m) (1:dVZ) ∈
   Submodule.span dVZ (Q:Set bdH):=by
  unfold aj0.gdG at amJ
  rw[amJ]
  exact Submodule.subset_span (W.r5X hm_sh)
 change gfC hC (MvPolynomial.monomial (bcS m) (1:dVZ))∈_
 refine Submodule.span_induction
  (p:=fun q _=>gfC hC q∈Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,mzv]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (gft c)
   have hsm:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c) *
     gfC hC q=cRF•gfC hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:ge1.gfI C hC q=0
 · change toFX L (ge1 C hC) (ge1.gfI C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨ge1.gfI C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma r6d(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
 let eXZ:ge4 L (ge1 C hC) ≃+* ge5 L (ge1 C hC):=RingEquiv.refl (ge1 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))):=by
  rw[r6c W hs hC amJ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    k74.k8k L (lg9 L ((k74.k8k L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:ge1 C hC:=(toFX L (ge1 C hC)).symm z
    let r0:k74 L:=(k74.k8k L).symm r
    have hr':(k74.k8k L).symm r'=lg9 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (k74 L) (ge1 C hC) r0*zK =
     algebraMap (k74 L) (ge1 C hC) (lg9 L ((k74.k8k L).symm r'))*zK
    rw[hr',lhc]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma gfU(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
  let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=
   (gfW W hC amJ).image _
  let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
   (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
 have hneS:(agu hC Q).Nonempty:=gfW W hC amJ
 let S_Z:Finset (ge5 L (ge1 C hC)):=S_fin_sw.image (toFX L (gfr L (ge1 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=gfV hC Q hm₀
 let y₀:ge5 L (ge1 C hC):=toFX L (gfr L (ge1 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr (gfV hC Q hm)
 let S_div:Finset (ge5 L (ge1 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:ge5 L (ge1 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=lw0 (RatFunc L) (ge5 L (ge1 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+k3D (RatFunc L) (ge5 L (ge1 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,lxj,k3E _ _ hy₀_ne v,
   lw1]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y +
     Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (ge5 L (ge1 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))) hΔ_shift
  rw[Divisor.deg_add,k1X (RatFunc L) (ge5 L (ge1 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[lw1]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.k1V (RatFunc L) (ge5 L (ge1 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (ge5 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':Set (ge5 L (ge1 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.k4j (RatFunc L) (ge5 L (ge1 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[lw1]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (ge5 L (ge1 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (ge5 L (ge1 C hC))):=by
   rw[r6d W hs hC amJ];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (ge5 L (ge1 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (ge5 L (ge1 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge5 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L]
  change ringChar L=0∨Module.finrank (k74 L) (gfr L (ge1 C hC))<ringChar L
  rw[(gfr.finrank_eq L (ge1 C hC)).2]
  exact ge1.ggg C hC
 have hG_le:=lx4.lyb
  (RatFunc L) (ge5 L (ge1 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end ghP.aae
end
/- QuartzStill -/
section
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
open mAa (mAZ)
open ghP.Curve (Model Family r5Y)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem aj0.weight_pos(hC:Witness C D):
  1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hle:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[lyB hYk_ne v,aj0.pole,mz0]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,lyB hYk_ne v];omega
  have h0:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
     (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v *
      (Place.deg (RatFunc L) (ge4 L (ge1 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk w *
      (Place.deg (RatFunc L) (ge4 L (ge1 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0:=fun v=>by
   have hv0:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v=0:=by rw[h0];rfl
   rw[lyB hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.k4j (RatFunc L) (ge4 L (ge1 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (ge4 L (ge1 C hC)):=
    { carrier:=
       (k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0:Set (ge4 L (ge1 C hC)))
      add_mem':=(k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using k32 (RatFunc L) (ge4 L (ge1 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v hc] }
   letI:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial dVZ:=f.map gft.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ gft.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    gfC hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map gft.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,mzv]
    change algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (gft.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←mzS hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.myI fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.k1V (RatFunc L) (ge4 L (ge1 C hC)) hle)
theorem agJ
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5433)
  (hC:Witness C D)
  (hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (ge4 L (ge1 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (a7X (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hpoleY_le:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[lyB hYk_ne v,aj0.pole,mz0]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.k1V _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>a7X (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136504:=fun γ hγ=>by
  dsimp only[s_of,a7X]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 let d0b:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178363≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.aqL γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,a7X,d0b,wordL]
   rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
  exact le_trans B.lGs (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←gfD hC];exact hv_z γ hγ
  rcases mAZ (ge1.ggg C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (d0b i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  r5Y Γ_C s_of hs_inj hs_deg d0b hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end ghP.aae
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
/- QuartzMissing -/
section
variable(W:aj0){C:Ideal bdH}{D:ℕ}
def r6e
  (hC:Witness C D):Finset (ge1 C hC):=
 (((W.finite).toFinset).image
  fun m=>ge1.gfI C hC (MvPolynomial.monomial m (1:dVZ))).filter (· ≠ 0)
lemma r5Z
  (hC:Witness C D){x:ge1 C hC}(hx:x∈r6e W hC):
  ∃e∈W.support,
   x=ge1.gfI C hC (MvPolynomial.monomial e (1:dVZ)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(W.finite).mem_toFinset.mp he,hEq.symm⟩
lemma r6f(hs:gdA C W.front)
  (hC:Witness C D):
  Submodule.span (RatFunc (RatFunc L))
   (((r6e W hC).image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.r5W hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:ge1.gfI C hC (MvPolynomial.monomial (bcS m) (1:dVZ))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨bcS m, ?_,rfl⟩,hm0⟩
   refine(W.finite).mem_toFinset.mpr ?_
   exact hm
lemma r6a(M:Curve.Model)(jet:K→Fin 4→dVZ)(hs:gdA C W.front)
   (hC:Witness C D)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
    (gfz (RatFunc L) (ge4 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=by
 dsimp only
 let S_fin:=r6e W hC
 have hS_rr_FX:((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
   Set (ge4 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):
    Set (ge4 L (ge1 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=r5Z W hC hx
  exact mzU hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L,ge4.finrank_eq]
  exact ge1.ggg C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,lar,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,lar,r6f W hs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) →
   ge4 L (ge1 C hC):=
  fun i=>(e_b i:ge4 L (ge1 C hC))
 have hs_exp:∀i, ∃e∈W.support,
   s i=gfC hC (MvPolynomial.monomial e (1:dVZ)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (ge1 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=r5Z W hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Curve.Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=lx4.lyu (RatFunc L) (ge4 L (ge1 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤W.pole hC (Sum.inl (v_of γ)):=mz2 hC _ _
   by_cases hΔ0:W.pole hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨gft
        (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzReady -/
section
open ghP.Curve (Model Family gfG gf6 gf5)
def gff(W:aj0)(jet:K→Fin 4→dVZ)(Ω:Finset K)(n:ℕ):Prop:=
 ∃Q:Finset bdH,W.gdG Q ∧
  ∀γ∈Ω, ∃g:L[X], ∀P∈Q, ∃q:L[X],q.natDegree≤n ∧
   MvPolynomial.aeval (jet γ) P=algebraMap L[X] dVZ (g*q)
theorem aj0.gfF{W:aj0}{Q:Finset bdH}(hQ:W.gdG Q)
  {x:Fin 4→dVZ}{n:ℕ}{g:L[X]}(hx:∀P∈Q, ∃q:L[X],
   q.natDegree≤n∧MvPolynomial.aeval x P=algebraMap L[X] dVZ (g*q)):
  ∃P∈Q, ∃r:L[X],r≠0 ∧
   MvPolynomial.aeval x P=algebraMap L[X] dVZ r:=by
 by_contra! hh
 have hzero:∀P∈Q,MvPolynomial.aeval x P=0:=by
  intro P hP
  obtain⟨q,_,he⟩:=hx P hP
  have hr:g*q=0:=Classical.byContradiction fun hn=>hh _ hP _ hn he
  rw[he,hr,map_zero]
 have hmem:(1:bdH)∈LinearMap.ker (MvPolynomial.aeval x).toLinearMap:=by
  refine(Submodule.span_le.mpr ?_:Submodule.span dVZ (Q:Set bdH) ≤
   LinearMap.ker (MvPolynomial.aeval x).toLinearMap) (W.one_mem hQ)
  exact fun P hP=>hzero _ hP
 change MvPolynomial.aeval x (1:bdH)=0 at hmem
 rw[map_one] at hmem
 exact one_ne_zero hmem
variable(W:aj0){C:Ideal bdH}{D:ℕ}
lemma r6b(M:Model)(jet:K→Fin 4→dVZ)
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000*dTi 178363 (131071+M.gfZ.toNat) L0<129*bb9)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)
  (hprep:gff W jet Γ_C (dTi 178363 (131071+M.gfZ.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  let k_deg:ℕ:=131071+M.gfZ.toNat
  let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,amJ,hfactor⟩:=hprep
 let S_fin:=agu hC Q
 have hne_S:S_fin.Nonempty:=gfW W hC amJ
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>gfV hC Q hm
 have hmiss_bound:=r6a W M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=gfU W hs hC amJ
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
  (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
 have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
  rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
  rw[gfR S hnoX S_fin hne_S,
   gfX W hC amJ,ha_cast]
 have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
  rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (gfB S) (gfo.gf0 S)≤2*(a:ℤ):=by
  rw[hRA_eq,ha_cast];exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
  (gfJ S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
      gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,gfD hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[gfu];rfl
    rw[h3] at hlt
    have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[gfD hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (gfG (algebraMap (RatFunc (RatFunc L))
       (ge4 L (ge1 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
    q.natDegree≤dTi 178363 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=aj0.gfF amJ hfact
    let m₀:ge1 C hC:=ge1.gfI C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) m₀ -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact gf5 S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[gf7];decide
 have heps_char:1000*dTi 178363 k_deg L0<129*ringChar L:=by
  rw[gf7];exact heps
 have hcore:=lxf hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (dTi 178363 k_deg L0)
  heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
 rw[hcard_split,gf7] at hcore
 rw[←ha_cast]
 dsimp only[k_deg,ε] at hcore ⊢
 simpa using hcore
end
end
end ghP.aae
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
section
open ghP.Curve (Model Family ggU)
open bd8.dTh (myN)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem r6x(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5433)
  (jet:K→Fin 4→dVZ)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] dVZ (a7X (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000*dTi 178363 (131071+M.gfZ.toNat) L0<129*bb9)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨gff W jet Γ_C (dTi 178363 (131071+M.gfZ.toNat) L0)):
  ((10000*Γ_C.card:ℕ):ℚ) ≤
   (ge9 178363 (131071+M.gfZ.toNat) L0:ℚ)*(W.weight hC:ℚ):=by
 by_cases hsmall:Γ_C.card≤1
 · have hwe:(1:ℚ)≤(W.weight hC:ℚ):=by
    unfold aj0.weight
    exact_mod_cast W.weight_pos hC
   have hK:=myN 178363 (131071+M.gfZ.toNat) L0 heps
   have hk':(10000:ℚ)≤(ge9 178363 (131071+M.gfZ.toNat) L0:ℚ):=
    le_trans (le_trans (by norm_num:(10000:ℚ)≤10000*(89/10))
     (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
   push_cast
   exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall:(Γ_C.card:ℚ)≤1) hwe)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>ggU hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178363 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
  have:=W.weight_pos hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
    (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:gft
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X,h₃ γ]
      change gft
       (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[gfu];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:gft
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X,h₀ γ]
      change gft
       (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
      exact gfu _
     rw[h0] at h;exact h
    have h89:=agJ W M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact r6b W M jet h₃ L0 hC hs heps
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
 unfold aj0.weight
 have hK:=myN 178363 k_deg L0 heps
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(ge9 178363 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
/- QuartzJet -/
section
open scoped Pointwise
open bd8.dTf (myv)
namespace aj0
variable{C:Ideal bdH}{D:ℕ}
def jet(L0:dTg)(hp:1≤L0.1):aj0 where
 support:=gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 finite:=gfl _ _ _ _ _
 zero:=ggl _ _ _ _ _
 value:=by simp[gfj,hp]
theorem gdH{L0:dTg}(hp:1≤L0.1):(jet L0 hp).front=Slice L0:=by
 ext m
 simp[front,jet,Slice,gfj,gfk,bcS]
theorem r6h{L0:dTg}(hp:1≤L0.1)(hch:geX L0)
  {Q:Finset bdH}(amJ:ghP.Curve.rb1 L0 Q):
  (jet L0 hp).gdG Q:=by
 unfold gdG aFk
 rw[amJ,Finset.coe_image,Set.Finite.coe_toFinset]
 have he:bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
   (jet L0 hp).support:=by
  ext m
  simp[bd8.gfi.gfj,jet,gfj]
  tauto
 rw[he]
variable(hC:Witness C D){L0:dTg}(hch:geX L0)
lemma r6i(hch:geX L0):
  mzY hC
   (gfj (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  mzY hC
   (gfj (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   mzY hC (gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0):=by
 let S₀:=gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=gfj 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=ggl _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=ggl _ _ _ _ _
 obtain⟨hset2,hset1⟩:=myv hch
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:mzY hC
   (gfj (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   mzY hC S₀+mzY hC S₀+mzY hC S₁:=by
  rw[mz1 hC (h2S₀ ▸ hset2).symm,
   mzZ hC h0_add h0₁,mzZ hC h0₀ h0₀]
 have hdiv1:mzY hC
   (gfj (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   mzY hC S₀+mzY hC S₁:=by
  rw[mz1 hC hset1.symm,mzZ hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 abel
theorem ggV(hch:geX L0)(hp:1≤L0.1):
  gfy C L0=((jet L0 hp).weight hC:ℚ):=by
 unfold weight pole
 unfold gfy
 rw[mzp hC (by omega) (by omega) (by omega) (by omega),
   mzp hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.k1Z,r6i hC hch]
 rfl
end aj0
end
end
end ghP.aae
/- QuartzPrepare -/
section
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
open ghP.Curve (ggT Model Family Admissible gg1 r5J)
theorem ggY(keep:ggT)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5433)
  (L0:dTg)(hch:geX L0)(hp:1≤L0.1)
  (hkeep:Admissible keep L0)(Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ):
  Γ_C.card≤1∨gff (aj0.jet L0 hp) (gg1 keep M F) Γ_C
   (dTi 178363 (131071+M.gfZ.toNat) L0):=by
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let d0b:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[a7X,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.aqL γ (hΓ_sub hγ)).bad.support
   178363≤S_γ.card∧ ∀i∈S_γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  intro γ hγ
  refine⟨(F.aqL γ (hΓ_sub hγ)).bad.lGs,fun i hi=> ?_⟩
  dsimp only[a7X,d0b,wordL]
  rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
 obtain⟨Q,amJ,hB_factor⟩:=ghP.Curve.r5N (h:=M.gfZ.toNat)
  hnode_inj hch.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
 exact Or.inr ⟨Q,aj0.r6h hp hch amJ,hB_factor⟩
end
end ghP.aae
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (dTi ge9)
open bd8.dTf (dTg geX gfy)
open Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.spanning(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hch:geX L0)(hp:1≤L0.1)
  (heps:1000*dTi 178363 (131071+(B.natDegree-a)) L0<129*bb9)
  (hcore:Core C)(hspan:gdA C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (ggX keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (ge9 178363 (131071+(B.natDegree-a)) L0:ℚ)*gfy C L0:=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).gfZ:=by simp[model]
 have ht:(model r (B.natDegree-a)).gfZ≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 rw[aj0.ggV hC hch hp,←hm]
 refine r6x (aj0.jet L0 hp) _ (npK h) hs ht
  (gg1 keep _ (npK h)) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[aj0.gdH]) (by rwa[hm]) Γ hΓ ?_
  (ggY keep _ (npK h) hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 rw[npL]
 exact hv z hz f hf
end ghP
end
end
namespace ghP.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.dTh (ge8 dTi ge9)
open scoped Pointwise
namespace aj0
/- QuartzSegment -/
section
def segment(i:Fin 4)(n:ℕ):Set (Fin 4 →₀ ℕ):=Finsupp.single i '' Set.Iic n
instance (i:Fin 4) (n:ℕ):Finite (segment i n):=
 ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma r6v(i:Fin 4)(n:ℕ):0∈segment i n:=by
 exact⟨0,Nat.zero_le _,Finsupp.single_zero _⟩
theorem r6s(i:Fin 4)(a b:ℕ):segment i (a+b)=segment i a+segment i b:=by
 ext m
 constructor
 · rintro ⟨j,hj,rfl⟩
   change j≤a+b at hj
   refine⟨_,⟨min j a,Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
    _,⟨j-min j a,Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
   dsimp only
   rw[←Finsupp.single_add,Nat.add_sub_of_le (min_le_left _ _)]
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
   exact⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma r6u(i:Fin 4):segment i 1={0,Finsupp.single i 1}:=by
 ext m
 constructor
 · rintro ⟨n,hn,rfl⟩
   change n≤1 at hn
   interval_cases n<;>simp
 · rintro (rfl|rfl)
   · exact r6v _ _
   · exact⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle(d a:ℕ)(hd:1≤d):aj0 where
 support:=segment 0 d+segment 1 a
 finite:=(segment 0 d).toFinite.add (segment 1 a).toFinite
 zero:=by simpa using Set.add_mem_add (r6v 0 d) (r6v 1 a)
 value:=by
  have h:Finsupp.single (0:Fin 4) 1∈segment 0 d:=⟨1,hd,rfl⟩
  simpa using Set.add_mem_add h (r6v 1 a)
theorem r6p{d:ℕ}(a:ℕ)(hd:1≤d):
  (rectangle d a hd).front=Rectangle d a:=by
 ext m
 constructor
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   have h₂:=DFunLike.congr_fun he 2
   simp[bcS] at h₀ h₁ h₂
   exact⟨h₀ ▸ hj,h₁ ▸ hk,h₂.symm⟩
 · rintro ⟨hj,hk,hl⟩
   refine⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
   simp[bcS,hl]
variable{C:Ideal bdH}{D:ℕ}(hC:Witness C D)
lemma r6t(i:Fin 4)(n:ℕ){h:ℕ}(hb:m6b C i h):
  Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (mzY hC (segment i n))≤ ↑(n*h):=by
 induction n with
 | zero=>
  let:Finite (segment i 0+segment i 0):=
   ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
  have he:=mz1 hC (r6s i 0 0)
  rw[mzZ hC (r6v _ _) (r6v _ _)] at he
  have hd:=congrArg (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))) he
  rw[Divisor.deg_add] at hd
  simp only[Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
  omega
 | succ n ih=>
  let:Finite (segment i n+segment i 1):=
   ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
  rw[mz1 hC (r6s i n 1),
   mzZ hC (r6v _ _) (r6v _ _),
   mz1 hC (r6u i),Divisor.deg_add,Nat.succ_mul n h,Nat.cast_add]
  exact add_le_add ih (hb D hC)
theorem r6o{d H T:ℕ}(a:ℕ)(hd:1≤d)
  (hu:m6b C 0 H)(ht:m6b C 1 T):
  (rectangle d a hd).weight hC≤ ↑(d*H+a*T):=by
 let:Finite (segment 0 d+segment 1 a):=
  ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
 unfold weight pole
 change Divisor.deg _ _ (mzY hC (segment 0 d+segment 1 a))≤_
 rw[mzZ hC (r6v _ _) (r6v _ _),Divisor.deg_add,Nat.cast_add]
 exact add_le_add (r6t hC _ _ hu) (r6t hC _ _ ht)
end
/- QuartzExpand -/
section
theorem r6l{W:aj0}{P:bdH}:P∈W.aFk↔
  ∃m∈W.support,MvPolynomial.monomial m (1:dVZ)=P:=by
 simp[aFk,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line(d:ℕ) (hd:1≤d):=jet (d,0,0,0) hd
theorem r6j{d:ℕ}(hd:1≤d):
  (line d hd).support=segment 0 d:=by
 ext m
 constructor
 · rintro ⟨h₃,h₂,h₁,hw,hu⟩
   dsimp only at h₃ h₂ h₁ hw hu
   refine⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
   ext i
   fin_cases i<;>simp<;>omega
 · rintro ⟨j,hj,rfl⟩
   change j≤d at hj
   simp[line,jet,gfj,hj]
def expand(Q:Finset bdH)(a:ℕ):Finset bdH:=
 (Q ×ˢ Finset.range (a+1)).image (fun p=>p.1*MvPolynomial.X (1:Fin 4)^p.2)
lemma r6k{Q:Finset bdH}{P:bdH}{a:ℕ}:
  P∈expand Q a↔ ∃R∈Q, ∃j≤a,R*MvPolynomial.X (1:Fin 4)^j=P:=by
 simp[expand,Finset.mem_image,and_assoc]
lemma r6r{d:ℕ}(hd:1≤d)(a:ℕ):
  (rectangle d a hd).aFk=expand (line d hd).aFk a:=by
 ext P
 rw[r6l,r6k]
 constructor
 · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
   refine⟨_,(line d hd).r5X (m:=m) (by rwa[r6j]),j,hj,?_⟩
   exact(MvPolynomial.monomial_add_single).symm
 · rintro ⟨R,hR,j,hj,rfl⟩
   obtain⟨m,hm,rfl⟩:=r6l.mp hR
   rw[r6j] at hm
   exact⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma r6w{Q R:Finset bdH}(a:ℕ)
  (hle:Submodule.span dVZ (Q:Set bdH)≤Submodule.span dVZ (R:Set bdH)):
  Submodule.span dVZ (expand Q a:Set bdH) ≤
   Submodule.span dVZ (expand R a:Set bdH):=by
 rw[Submodule.span_le]
 intro P hP
 obtain⟨U,hY,j,hj,rfl⟩:=r6k.mp hP
 have hY':=hle (Submodule.subset_span (a:=U) hY)
 exact Submodule.span_induction
  (p:=fun U _=>U*MvPolynomial.X (1:Fin 4)^j ∈
   Submodule.span dVZ (expand R a:Set bdH))
  (fun X₀ hX=>Submodule.subset_span (r6k.mpr ⟨X₀,hX,j,hj,rfl⟩))
  (by rw[zero_mul];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[add_mul];exact Submodule.add_mem _ hx hy)
  (fun r _ _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ r hx) hY'
theorem r6q{d:ℕ}{hd:1≤d}{Q:Finset bdH}(a:ℕ)
  (hQ:(line d hd).gdG Q):
  (rectangle d a hd).gdG (expand Q a):=by
 unfold gdG at *
 rw[r6r]
 exact le_antisymm (r6w a hQ.le) (r6w a hQ.ge)
theorem hOl{d:ℕ}{hd:1≤d}{Q:Finset bdH}
  (hQ:(line d hd).gdG Q){P:bdH}(hP:P∈Q)
  {x y:Fin 4→dVZ}(hxy:x 0=y 0):
  MvPolynomial.aeval x P=MvPolynomial.aeval y P:=by
 have hm:P∈Submodule.span dVZ ((line d hd).aFk:Set bdH):=by
  rw[←hQ]
  exact Submodule.subset_span hP
 refine Submodule.span_induction
  (p:=fun R _=>MvPolynomial.aeval x R=MvPolynomial.aeval y R)
  ?_ (by simp) (fun _ _ _ _ hx hy=>by simp only[map_add,hx,hy])
  (fun r _ _ hx=>by simp only[map_smul,hx]) hm
 intro R hR
 obtain⟨m,hm,rfl⟩:=r6l.mp hR
 rw[r6j] at hm
 obtain⟨j,_,rfl⟩:=hm
 rw[←MvPolynomial.X_pow_eq_monomial]
 simp[hxy]
end
end aj0
end
end ghP.aae
end
section
set_option maxRecDepth 10000
/- QuartzScale -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (dTi ge9)
open bd8.dTf (dTg geX)
open ghP.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Curve.m6f{T k:ℕ}{L0:dTg}(hlam:dTi T k L0≤18720360):
  1000*dTi T k L0<129*bb9∧ge9 T k L0≤89000:=by
 exact Curve.mWI hlam
theorem aae.gff.rectangle{d n:ℕ}(A:ℕ){hd:1≤d}
  {x:K→Fin 4→dVZ}(hx:∀z,x z 0=m6A g z 0)
  (hp:gff (aj0.line d hd) x Γ n):
  gff (aj0.rectangle d A hd) (m6A g) Γ n:=by
 obtain⟨Q,hQ,he⟩:=hp
 refine⟨_,aj0.r6q A hQ,?_⟩
 intro z hz
 obtain⟨g₀,hg₀⟩:=he z hz
 refine⟨g₀,?_⟩
 intro R hR
 obtain⟨P,hP,j,_,rfl⟩:=aj0.r6k.mp hR
 obtain⟨q,hq,heq⟩:=hg₀ P hP
 refine⟨q*Polynomial.C ((algebraMap K L (σ z))^j),
  (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
 rw[map_mul,aj0.hOl hQ hP (hx z).symm,heq,map_pow,aeval_X]
 change algebraMap (Polynomial L) dVZ (g₀*q) *
  (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (σ z))))^j=_
 rw[map_mul _ g₀ q,map_mul _ g₀ (q*_),
  map_mul _ q (Polynomial.C _),map_pow Polynomial.C,map_pow,mul_assoc]
theorem r6g{c k h:ℕ}{v:ℤ}
  (hp:((10000*c:ℕ):ℚ)≤(k:ℚ)*(v:ℚ))
  (hv:v≤(h:ℤ)):10000*c≤k*h:=by
 have hv':(v:ℚ)≤(h:ℚ):=by exact_mod_cast hv
 exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end ghP
end
end
/- QuartzRectJet -/
section
set_option profiler true
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (dTi ge9)
open bd8.dTf (dTg geX)
open ghP.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.r6m(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d:ℕ}(A:ℕ)(hd:1≤d)
  (hs:0≤(model r (B.natDegree-a)).gfZ)
  (ht':(model r (B.natDegree-a)).gfZ≤5433):
  Γ.card≤1∨gff (aj0.rectangle d A hd) (m6A g) Γ
   (dTi 178363 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)):=by
 let x:=gg1 value _ (npK h)
 have he:∀z,x z 0=m6A g z 0:=by
  intro z
  dsimp only[x]
  rw[npL]
  rfl
 have hc:geX (d,0,0,0):=
  ⟨Nat.le_refl _,Nat.zero_le _,le_rfl,le_rfl⟩
 have ha:Admissible value (d,0,0,0):=⟨.inr rfl,.inr rfl⟩
 let m:=dTi 178363 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)
 have hmap:gff (aj0.line d hd) x Γ m →
   gff (aj0.rectangle d A hd) (m6A g) Γ m:=
  gff.rectangle (hd:=hd) (x:=x) (Γ:=Γ) (g:=g) A he
 exact Or.imp_right hmap (ggY value _ (npK h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end ghP
end
end
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (dTi ge9)
open bd8.dTf (dTg geX)
open ghP.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzRectUpper -/
section
theorem Input.r6n(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d A H T:ℕ}{C:Ideal bdH}(hd:1≤d)
  (heps:1000*dTi 178363 (131071+(B.natDegree-a)) (d,0,0,0)<129*bb9)
  (hcore:Core C)(hspan:gdA C (Rectangle d A))
  (hu:m6b C 0 H)(ht:m6b C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (m6A g z) f=0):
  10000*Γ.card≤ge9 178363 (131071+(B.natDegree-a)) (d,0,0,0)*(d*H+A*T):=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).gfZ:=by simp[model]
 have ht':(model r (B.natDegree-a)).gfZ≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 rw[←hm]
 refine r6g (c:=Γ.card) (k:=ge9 178363 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)) (h:=d*H+A*T) (v:=(aj0.rectangle d A hd).weight hC) ?_
  (aj0.r6o hC A hd hu ht)
 refine r6x (aj0.rectangle d A hd) _ (npK h) hs ht'
  (m6A g) (fun _=>rfl) ?_ (d,0,0,0) hC
  (by rw[aj0.r6p];exact hspan) (by rw[hm];exact heps) Γ hΓ (fun z hz f hf=>hv z hz f hf) ?_
 · intro z
   change algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L z)) =
    algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (z-0)))
   rw[sub_zero]
 · exact h.r6m hΓ A hd hs ht'
end
/- QuartzRectangle -/
section
theorem Input.rectangle(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {A H T:ℕ}{C:Ideal bdH}(hcore:Core C)(hspan:gdA C (Rectangle 1000 A))
  (hu:m6b C 0 H)(ht:m6b C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (m6A g z) f=0):
  10000*Γ.card≤89000*(1000*H+A*T):=by
 have hk:131071+(B.natDegree-a)≤136504:=by have:=h.upper;omega
 obtain⟨heps,ad3⟩:=Curve.m6f
  ((Curve.m6q (T:=178363) (L0:=(1000,0,0,0)) hk).trans (by decide))
 exact(h.r6n (d:=1000) hΓ (by decide) heps hcore hspan hu ht hv).trans
  (Nat.mul_le_mul_right _ ad3)
end
end ghP
end
end
end
/- IrisGeoLabels -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw.baA abk.Geometry
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open a6J.a6M (σ)
open ghP.Curve (ggT ggX)
open ghP.aae (m6A)
variable{g:a5j}{w z:K}{t:Finset K}{h:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
def label:K →+* Ω:=
 (algebraMap dVZ Ω).comp ((algebraMap (Polynomial L) dVZ).comp
  (Polynomial.C.comp (algebraMap K L)))
theorem uhR:Function.Injective label:=label.injective
theorem arP(g:a5j)(w z:K):point g w z 3=label z-label w:=
 map_sub label z w
private theorem lbl(n:ℕ)(x:K):
  algebraMap dVZ Ω ((algebraMap (Polynomial L) dVZ
   (Polynomial.C (algebraMap K L x)))^n)=label (x^n):=by
 rw[map_pow]
 exact(map_pow label x n).symm
private theorem uhQ(a b c d e:dVZ):
  (![a,b,c,d,e]:Fin 5→dVZ) 4=e:=rfl
theorem aum(g:a5j)(w z:K):point g w z 4=label (σ z)-label (σ w):=by
 unfold point kfg
 rw[uhQ,lbl]
 rw[←map_sub,←map_sub]
 rfl
def lTu(keep:ggT)(w:K):Fin 4→R:=
 ![MvPolynomial.X 0,if keep.first then MvPolynomial.X 1 else 0,
  if keep.second then MvPolynomial.X 2 else 0,MvPolynomial.X 3+MvPolynomial.C (label w)]
def uhS(w:K):Fin 4→R:=
 ![MvPolynomial.X 0,MvPolynomial.X 4+MvPolynomial.C (label (σ w)),0,
  MvPolynomial.X 3+MvPolynomial.C (label w)]
theorem t89(g:a5j)(w z:K)(keep:ggT)(i:Fin 4):
  aeval (point g w z) (lTu keep w i)=algebraMap dVZ Ω (ggX keep g z i):=by
 fin_cases i
 · exact MvPolynomial.aeval_X (point g w z) 0
 · by_cases h:keep.first=true
   · simp[lTu,ggX,h,point,kfg]
   · simp[lTu,ggX,h]
 · by_cases h:keep.second=true
   · simp[lTu,ggX,h,point,kfg]
   · simp[lTu,ggX,h]
 · change aeval (point g w z) (MvPolynomial.X 3+MvPolynomial.C (label w))=label z
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,arP]
   exact sub_add_cancel _ _
theorem uhT(g:a5j)(w z:K)(i:Fin 4):
  aeval (point g w z) (uhS w i)=algebraMap dVZ Ω (m6A g z i):=by
 fin_cases i
 · exact MvPolynomial.aeval_X (point g w z) 0
 · change aeval (point g w z) (MvPolynomial.X 4+MvPolynomial.C (label (σ w)))=label (σ z)
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,aum]
   exact sub_add_cancel _ _
 · simp[uhS,m6A]
 · change aeval (point g w z) (MvPolynomial.X 3+MvPolynomial.C (label w))=label z
   rw[map_add,MvPolynomial.aeval_X,MvPolynomial.aeval_C,arP]
   exact sub_add_cancel _ _
theorem t9a(g:a5j)(keep:ggT):Function.Injective (ggX keep g):=
 fun _ _ h=>ghP.Curve.r5T keep g (congrFun h 3)
theorem uhU(g:a5j):Function.Injective (m6A g):=
 fun _ _ h=>ghP.Curve.r5T ghP.Curve.value g (congrFun h 3)
theorem uhW(i:Fin 5):MvPolynomial.X i∈standard (Fin 5) Ω:=by
 simp[standard,MvPolynomial.mem_restrictTotalDegree]
theorem uhP(i:Fin 5)(c:Ω):MvPolynomial.X i+MvPolynomial.C c∈standard (Fin 5) Ω:=
 Submodule.add_mem _ (uhW i) (by simp[standard,MvPolynomial.mem_restrictTotalDegree])
theorem t9b(w:K)(keep:ggT)(i:Fin 4):lTu keep w i∈standard (Fin 5) Ω:=by
 fin_cases i
 · exact uhW _
 · by_cases h:keep.first=true<;>simp[lTu,h,uhW]
 · by_cases h:keep.second=true<;>simp[lTu,h,uhW]
 · exact uhP _ _
theorem uhV(w:K)(i:Fin 4):uhS w i∈standard (Fin 5) Ω:=by
 fin_cases i
 · exact uhW _
 · exact uhP _ _
 · exact Submodule.zero_mem _
 · exact uhP _ _
theorem Packet.input(p:Packet g w t h)(hl:980≤h)(hu:h≤5433):
  ∃r B V F a,ghP.Input r g t B V F a w∧B.natDegree-a=h:=by
 obtain⟨r,B,V,F,a,hc,hh,he,_⟩:=p
 exact⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end ahk.Geo
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
namespace ghP.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
open MvPolynomial Finset
open dRo.dTh (dVZ bdH bb9)
open K1 (K I)
open a6C (L a7X)
open scoped Classical BigOperators
open dRo.mvx (mv4 mvy mvG mv3)
open bd8.dTf
open bd8.mES (mEZ mEV mEW)
open dRo.mCk (mDp mDq)
open bd8.dTh (ge9 dTi)
open dRo.kbB (mDY)
def npv:bdH →ₐ[dVZ] bdH:=aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma npw{P:bdH}(hP:P.degreeOf 2=0):npv P=P:=by
 classical
 have hmem:∀m∈P.support,m 2=0:=by
  intro m hm
  rw[degreeOf_eq_sup] at hP
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f:=fun t:Fin 4 →₀ ℕ=>t 2) hm).trans hP.le)
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,hmem _ hm]
 simp[npv,algebraMap_eq]
lemma npG(P:bdH):MvPolynomial.X 2∣P-npv P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>simp[npv]
 | add p q hp hq=>rw[map_add,add_sub_add_comm];exact dvd_add hp hq
 | mul_X p k hp=>
  have hk:(MvPolynomial.X 2:bdH)∣MvPolynomial.X k-npv (MvPolynomial.X k):=by
   fin_cases k<;>simp[npv]
  rw[map_mul]
  convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
   (dvd_mul_of_dvd_right hk (npv p)) using 1
  ring
def agK(f:bdH):=Ideal.span {MvPolynomial.X 2,f}
lemma npC{f:bdH}(hplane:npv f=f)(Q:bdH):
  Q∈agK f↔f∣npv Q:=by
 have he:agK f=Ideal.span {MvPolynomial.X 2}⊔Ideal.span {f}:=by
  rw[agK,Ideal.span_insert,sup_comm]
 rw[he]
 constructor
 · intro h
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
   obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp ha
   obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
   have hv:npv (MvPolynomial.X 2)=0:=by simp[npv]
   rw[map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
   exact dvd_mul_right _ _
 · intro h
   have h1:=Ideal.mem_span_singleton.mpr (npG Q)
   have h2:=Ideal.mem_span_singleton.mpr h
   exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma npE{f:bdH}(hf:Irreducible f)(hplane:npv f=f):
  (agK f).IsPrime:=by
 have hp:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
 constructor
 · intro htop
   have hu:=(npC hplane 1).mp (by rw[htop];trivial)
   rw[map_one] at hu
   exact hf.not_isUnit (isUnit_of_dvd_one hu)
 · intro a b hab
   rw[npC hplane,map_mul] at hab
   rw[npC hplane,npC hplane]
   exact hp.dvd_or_dvd hab
lemma npD{f:bdH}(hf:Irreducible f)(hplane:npv f=f):
  (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (agK f):=
 ⟨⟨npE hf hplane,le_rfl⟩,fun _ h _=>h.2⟩
lemma npF{f:bdH}(hf:f≠0)(hplane:npv f=f):
  ¬ MvPolynomial.X 2∣f:=by
 rintro ⟨a,ha⟩
 apply hf
 calc
  f=npv f:=hplane.symm
  _=0:=by rw[ha,map_mul];simp[npv]
lemma npB{f g:bdH}(hf:Irreducible f)
  (hplane:npv f=f)(hg:g∉agK f){x y:mwh}
  (hx:geX x.1)(hy:geX y.1)
  (hfx:mwv f x)(hgy:mwv g y)
  (T:Finset (Ideal bdH))
  (hT:∀C∈T,(agK f⊔Ideal.span {g}).IsMinimalPrime C)
  (v:mwh)(hv:geX v.1):
  ∑C∈T,mxj C v≤(I4 x y mwC v:ℚ):=by
 let P:=agK f
 have hP:=npE hf hplane
 have hmin:=npD hf hplane
 have hir:Irreducible (MvPolynomial.X 2:bdH):=prime_X.irreducible
 have hn:=npF hf.ne_zero hplane
 obtain⟨hd,hnd⟩:=mEV hir hn hmin
 let cs:Fin 4→mwh:= ![v,y,myy,myy]
 have hcov:mwi cs:=mxi (i:=2) (by simp[cs,mx4,mx3])
 have hc:∀i,geX (cs i).1:=fun i=>by
  fin_cases i<;>first | exact hv | exact hy | exact mxc
 have hdiv:=mxr hcov P {0} 1 hP (by decide) (by simpa using hd)
  g (by simpa[cs] using hgy) hg T id (fun _=>1) (Set.injOn_id _)
  (fun C hC=>⟨hT C hC,mv3 (hT C hC)⟩)
 have hsum: ∑C∈T,((1:ℕ):ℚ)*mya cs C {0}= ∑C∈T,mxj C v:=by
  refine Finset.sum_congr rfl fun C hC=> ?_
  rw[Nat.cast_one,one_mul]
  have hdim:=(mEW hP hd hnd hg (hT C hC)).1
  exact myc hdim hc
   (by simp[cs,mx4,mx3,mwX,mwW,myy,myx])
 dsimp only[id] at hdiv
 rw[hsum,show insert (1:Fin 4) ({0}:Finset (Fin 4))={0,1} by decide] at hdiv
 have hb:=mEZ mw6 hx hv hy hir hn mxO hfx
  {P} (fun S hS=>by rw[Finset.mem_singleton.mp hS];exact hmin)
 rw[Finset.sum_singleton,mwz,mwB,mwA] at hb
 exact hdiv.trans hb
lemma npt{C:Ideal bdH}(hC:C.IsPrime)
  {a b:Fin 4→dVZ}(ha:C≤ mv4 a)(hb:C≤ mv4 b)
  {i:Fin 4}(hab:a i≠b i):
  ∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X i) f∉C:=by
 intro f
 induction hdeg:f.natDegree using Nat.strong_induction_on generalizing f with
 | ind n ih=>
  intro hf h
  have hev:f.eval (a i)=0:=by
   have h0:=RingHom.mem_ker.mp (ha h)
   have he:MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f)=f.eval (a i):=by
    clear hdeg ih hf h h0 n
    induction f using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n r=>simp[Polynomial.eval_monomial]
   rwa[he] at h0
  obtain⟨g,hg⟩:=Polynomial.dvd_iff_isRoot.mpr hev
  rw[hg,map_mul] at h
  rcases hC.mem_or_mem h with h1|h2
  · have hb0:=RingHom.mem_ker.mp (hb h1)
    simp only[map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
    exact hab hb0.symm
  · have hg0:g≠0:=fun he=>hf (by rw[hg,he,mul_zero])
    have hd:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
    rw[←hg,Polynomial.natDegree_X_sub_C] at hd
    exact ih g.natDegree (by omega) g rfl hg0 h2
theorem npz(keep:ggT)(M:Model){Γ:Finset K}(F:Family M Γ):
  Function.Injective fun γ=>gg1 keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) dVZ he
 exact sub_left_inj.mp hm
lemma npy(keep:ggT)(M:Model){Γ:Finset K}(F:Family M Γ):
  Set.InjOn (fun γ=>gg1 keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:a7X (F.scalar a)=a7X (F.scalar b):=
  IsFractionRing.injective (Polynomial L) dVZ he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge(x y:mwh)(l:dTg)(R:ℕ):ℤ:=
 10000*I4 x y mwC mwC+10000*I4 x y mwC mwU +
 (R:ℤ)*I4 x y mwC (l,0)
theorem npu(keep:ggT)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hlo:0≤M.gfZ)(hhi:M.gfZ≤5433)
  {f g:bdH}(hf:Irreducible f)(hp:npv f=f)(hg:npv g=g)(hnd:¬f∣g)
  {x y:mwh}(hx:geX x.1)(hy:geX y.1)
  (hfx:mwv f x)(hgy:mwv g y)
  {l:dTg}(hkeep:Admissible keep l)(hch:geX l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*dTi 178363 (131071+M.gfZ.toNat) l<129*bb9)
  (hk:ge9 178363 (131071+M.gfZ.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y mwC mwU<(bb9:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (gg1 keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (gg1 keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=npE hf hp
 have hir:Irreducible (MvPolynomial.X 2:bdH):=prime_X.irreducible
 have hgP:g∉agK f:=by rw[npC hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=mEV hir (npF hf.ne_zero hp) (npD hf hp)
 let J:=agK f⊔Ideal.span {g}
 let Q (γ:K):=gg1 keep M F γ
 let pts (C:Ideal bdH):=Δ.filter fun γ=>C≤ mv4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤ mv4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[agK,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,gg1,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(mv4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=npB hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.gfZ.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*mxj C mwC+10000*mxj C mwU +
    (R:ℚ)*mxj C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=mEW hP hdim hndim hgP hc
  have hnonneg (v:mwh):0≤ mxj C v:=
   myd _ C {0} (by simpa using hc1)
  have hJ:=hnonneg mwC
  have hV:=hnonneg mwU
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [mDp hc.isPrime hc1 hc0 ha hx3]
    · linarith [mDq hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤ mv4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤ mv4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=npt hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (npz keep M F h))
  have hy0:=npt hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (npy keep M F (hsub ha) (hsub hb) h))
  have hdeg:mxj C mwU<(bb9:ℚ):=by
   have h:=npB hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) mwU mw7
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J agK;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=mDY (k:=0) (L0:=l)
   hch hpos (by
    change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857
    simp) hc.isPrime hc1 hz hy0 hdeg
   mw6 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   mxO hfx hgy hc
  have hi':=npA keep M F hlo hhi l C hkeep (npx (T':=178363) (k':=131071+M.gfZ.toNat) hi heps)
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[mxp hc1 hch] at hi'
  push_cast at hi'
  have hkk:(ge9 178363 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
  have hll:=mul_le_mul_of_nonneg_right hkk hL
  unfold k at hll
  linarith
 have hb:(Δ.card:ℚ)≤ ∑C∈T,((pts C).card:ℚ):=by
  exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
 have ht:=Finset.sum_le_sum hone
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at ht
 have hc:10000*(Δ.card:ℚ)≤(charge x y l R:ℚ):=by
  unfold charge
  push_cast
  linarith [hdv mwC mw6,hdv mwU mw7,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end ghP.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (ge8 dTi ge9)
open bd8.dTf
open geU (gft gfu)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
variable{d e l R:ℕ}{P:bdH}
theorem np8(h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)
  (hd:P.degreeOf 0≤d)(he:P.degreeOf 3≤e):
  mwv P ((d,0,0,0),e):=by
 intro m hm
 have h0:=(le_degreeOf_of_mem_support 0 hm).trans hd
 have h1:=(le_degreeOf_of_mem_support 1 hm).trans h₁.le
 have h2:=(le_degreeOf_of_mem_support 2 hm).trans h₂.le
 have h3:=(le_degreeOf_of_mem_support 3 hm).trans he
 exact⟨h3,h2,by omega,by omega,by change m 0+m 1+m 2≤d;omega⟩
theorem nqb(hp:P≠0)(h₁:P.degreeOf 1=0):¬ MvPolynomial.X 1∣P:=by
 rintro ⟨f,hf⟩
 have hn:f≠0:=fun h=>hp (hf.trans (by rw[h,mul_zero]))
 rw[hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
 simp at h₁
theorem np7(d e l R:ℕ):
  charge (myj,0) ((d,0,0,0),e) (l,0,0,0) R =
   10000*(d:ℤ)+10000*(e:ℤ)+(R:ℤ)*l*e:=by
 simp[charge,I4,M4,M4Z,mw0,myj,mwC,mwU]
 ring
theorem nqa(M:Model)(G:Family M t)(hlo:0≤M.gfZ)
  (hhi:M.gfZ≤5433)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<bb9)
  (heps:1000*dTi 178363 (131071+M.gfZ.toNat) (l,0,0,0)<129*bb9)
  (hk:ge9 178363 (131071+M.gfZ.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (gg1 value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:bdH):=prime_X.irreducible
 have hy:geX (((d,0,0,0),e):mwh).1:=by simp[geX]
 have hfix:npv (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[npv]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (myj,0) ((d,0,0,0),e) mwC mwU<(bb9:ℤ):=by
  simpa[I4,M4,M4Z,mw0,myj,mwC,mwU] using hdp
 have hx:geX ((myj,0):mwh).1:=mw9
 have hv':∀z∈Γ,eval (gg1 value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=npu value rfl M G hlo hhi hir hfix (npw h₂)
  (nqb hp h₁) hx hy mxN (np8 h₁ h₂ hd he) hkeep
  (by simp[geX]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[np7] at h
 exact_mod_cast h
end Curve
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- QuartzLinear -/
section
open Finset Polynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section Transfer
open Matrix
variable{R E D ι:Type*} [CommRing R][Field E][Field D][Fintype ι][DecidableEq ι]
theorem np1{j:R →+* E}(hj:Function.Injective j)(ρ:R →+* D)
  (A:Matrix ι ι R){v:ι→E}(hne:v≠0)(hv:(A.map j) *ᵥ v=0):
  ∃w≠0,(A.map ρ) *ᵥ w=0:=by
 have hd:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 have hz:=hj (((j.map_det A).trans hd).trans (map_zero j).symm)
 exact(ρ.map_det A).symm.trans (by rw[hz,map_zero])
end Transfer
section Linear
variable{k:ℕ}
private abbrev aAv(k:ℕ):=Fin k ⊕ Fin k
private def rows{R:Type*} [CommRing R](s y:aAv k→R):
  Matrix (aAv k) (aAv k) R:=
 Matrix.of fun i=>Sum.elim
  (fun j:Fin k=>y i*s i^j.val)
  (fun j:Fin k=>s i^j.val)
private theorem npS{R E:Type*} [CommRing R][CommRing E]
  (s y:aAv k→R)(j:R →+* E):
  (rows s y).map j=rows (j ∘ s) (j ∘ y):=by
 ext i b
 cases b<;>simp only[Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem dfg{R:Type*} [CommRing R](s y v:aAv k→R)(i:aAv k):
  (rows s y).mulVec v i =
   y i*(∑j:Fin k,s i^j.val*v (.inl j)) +
    ∑j:Fin k,s i^j.val*v (.inr j):=by
 rw[Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
 simp only[Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem npQ{E:Type*} [Field E]{s y v:aAv k→E}{d:E}
  (hl:Function.Injective (fun j:Fin k=>s (.inl j)))
  (hr:Function.Injective (fun j:Fin k=>s (.inr j)))
  (he:∀j,y (.inl j)=d)(hne:∀j,y (.inr j)≠d)
  (hv:(rows s y).mulVec v=0):v=0:=by
 have ha:(fun j:Fin k=>d*v (.inl j)+v (.inr j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
  intro i
  have h:=congrFun hv (.inl i)
  rw[dfg,he,mul_sum] at h
  simp only[mul_add,sum_add_distrib]
  simpa only[Pi.zero_apply,mul_left_comm d] using h
 have hb:(fun j:Fin k=>v (.inl j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
  intro i
  have h:=congrFun hv (.inr i)
  rw[dfg,Pi.zero_apply] at h
  have hc: ∑j:Fin k,s (.inr i)^j.val*(d*v (.inl j)+v (.inr j))=0:=by
   simp only[show ∀j:Fin k,d*v (.inl j)+v (.inr j)=0 from fun j=>congrFun ha j,
    mul_zero,sum_const_zero]
  simp only[mul_add,sum_add_distrib,←mul_left_comm d,←mul_sum] at hc
  apply(mul_eq_zero.mp (show(y (.inr i)-d) *
    (∑j:Fin k,s (.inr i)^j.val*v (.inl j))=0 by
   rw[sub_mul]
   exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
  exact sub_ne_zero.mpr (hne i)
 ext j
 cases j with
 | inl j=>exact congrFun hb j
 | inr j=>
  have h:d*v (.inl j)+v (.inr j)=0:=congrFun ha j
  simpa only[show v (.inl j)=0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem npR{E:Type*} [Field E]{s y:aAv k→E}
  {P Q:Polynomial E}(hp:P.natDegree<k)(hq:Q.natDegree<k)
  (hn:P≠0∨Q≠0)
  (hv:∀j,y j*P.eval (s j)+Q.eval (s j)=0):
  ∃v≠0,(rows s y).mulVec v=0:=by
 let v:aAv k→E:=Sum.elim (fun j=>P.coeff j.val) (fun j=>Q.coeff j.val)
 refine⟨v,?_,?_⟩
 · intro h
   rcases hn with hn|hn
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
 · funext i
   rw[dfg,Pi.zero_apply]
   have h:=hv i
   rw[eval_eq_sum_range' hp,eval_eq_sum_range' hq,←Fin.sum_univ_eq_sum_range,
    ←Fin.sum_univ_eq_sum_range] at h
   simpa only[v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem npH{Γ:Finset K}(h:k≤Γ.card):
  ∃f:Fin k→K,Function.Injective f∧ ∀i,f i∈Γ:=by
 obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin k)≤Fintype.card Γ by simpa using h)
 exact⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,fun i=>(f i).property⟩
theorem npO{e:ℕ}{P Q:Polynomial a6N}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,awu (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  kbQ r g Γ e:=by
 intro i
 by_contra! hbad
 obtain⟨l,hl,hleft⟩:=npH (k:=e+1) hbad.1
 obtain⟨m,hm,hright⟩:=npH (k:=e+1) hbad.2
 let z:aAv (e+1)→K:=Sum.elim l m
 have hz (j):z j∈Γ:=by
  cases j with
  | inl j=>exact(mem_filter.mp (hleft j)).1
  | inr j=>exact(mem_filter.mp (hright j)).1
 let s (j):=C (algebraMap K L (z j))
 let y (j):=a7X (g (z j))
 let ρ:=evalRingHom (algebraMap K L (P1.node i))
 let ι:=algebraMap (Polynomial L) a6N
 have hs:ι ∘ s=seed ∘ z:=by
  funext j
  exact RatFunc.algebraMap_C _
 obtain⟨v,hv₀,hv₁⟩:=npR (s:=seed ∘ z) (y:=ι ∘ y)
  (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j=>hv (z j) (hz j))
 rw[←hs,←npS] at hv₁
 obtain⟨u,hu₀,hu₁⟩:=np1 (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
 rw[npS] at hu₁
 have hse (j):(ρ ∘ s) j=algebraMap K L (z j):=eval_C
 have hye (j):(ρ ∘ y) j=algebraMap K L ((g (z j)).eval (P1.node i)):=
  eval_map_apply _ _
 refine hu₀ (npQ (d:=algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
 · intro x y h
   simp only[hse] at h
   exact hl ((algebraMap K L).injective h)
 · intro x y h
   simp only[hse] at h
   exact hm ((algebraMap K L).injective h)
 · intro j
   rw[hye]
   exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
 · intro j h
   rw[hye] at h
   exact(mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.m6u(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {e:ℕ}(he:1≤e){P Q:Polynomial a6N}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,awu (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  Γ.card<7*e:=
 h.npP hΓ he (npO hP hQ hn hv)
end Linear
end
/- QuartzSlices -/
section
open MvPolynomial Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{d:Fin 4 →₀ ℕ}{i j:ℕ}
theorem npU(z:K):seed (σ z)=seed z^p:=by
 change seed (z^p)=seed z^p
 simp only[seed,map_pow]
def tag(d:Fin 4 →₀ ℕ):ℕ:=d 2+p*d 3
def a8L(H:Law):ℕ:=degreeOf 2 H+p*degreeOf 3 H
def npW(H:Law)(i j:ℕ):=
 H.support.filter fun d=>d 0=i∧d 1=j
def slice(H:Law)(i j:ℕ):Polynomial a6N:=
 ∑d∈npW H i j,Polynomial.monomial (tag d) (H.coeff d)
theorem npY(H:Law)(i j:ℕ):(slice H i j).natDegree≤a8L H:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hs:d∈H.support:=(mem_filter.mp hd).1
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
   (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem np2(h:degreeOf 2 H<p):Set.InjOn tag (npW H i j):=by
 intro u hu v hv he
 obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
 obtain⟨hv,hv₀,hv₁⟩:=mem_filter.mp hv
 have hu₂:=(le_degreeOf_of_mem_support 2 hu).trans_lt h
 have hv₂:=(le_degreeOf_of_mem_support 2 hv).trans_lt h
 unfold tag at he
 unfold a6J.a6M.p at hu₂ hv₂ he
 ext k
 fin_cases k
 · exact hu₀.trans hv₀.symm
 · exact hu₁.trans hv₁.symm
 · change u 2=v 2
   omega
 · change u 3=v 3
   omega
theorem npX(h:degreeOf 2 H<p)(hd:d∈npW H i j):
  (slice H i j).coeff (tag d)=H.coeff d:=by
 rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
 intro u hu hne
 exact Polynomial.coeff_monomial_of_ne _ (fun he=>hne (np2 h hd hu he).symm)
theorem npZ(h:degreeOf 2 H<p)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have hc:=npX (i:=d 0) (j:=d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact(mem_support_iff.mp hd) hc.symm
theorem np0(h:degreeOf 2 H<p)(hd:d∈H.support)
  (hv:∀z∈Γ,(slice H (d 0) (d 1)).eval (seed z)=0):
  Γ.card≤a8L H:=
 (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (npZ h hd)
  npV.injOn hv).trans (npY ..)
def npM(d:Fin 4 →₀ ℕ):=(d 0,d 1)
theorem npJ(S:Finset (ℕ×ℕ))(hs:∀d∈H.support,npM d∈S)
  (u v:a6N)(z:K):
  eval ![u,v,seed z,seed (σ z)] H =
   ∑k∈S,u^k.1*v^k.2*(slice H k.1 k.2).eval (seed z):=by
 rw[eval_eq',←sum_fiberwise_of_maps_to hs]
 refine sum_congr rfl fun k _=> ?_
 rw[slice,Polynomial.eval_finsetSum,mul_sum]
 have he:(H.support.filter fun d=>npM d=k)=npW H k.1 k.2:=by
  cases k
  ext d
  simp only[mem_filter,npW,npM,Prod.mk.injEq]
 rw[he]
 refine sum_congr rfl fun d hd=> ?_
 obtain⟨_,hd₀,hd₁⟩:=mem_filter.mp hd
 rw[Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
 change H.coeff d*(u^k.1*v^k.2*seed z^d 2*seed (σ z)^d 3)=_
 rw[npU,tag,pow_add,pow_mul]
 ac_rfl
theorem npI(hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)
  (g:a5j)(z:K):
  eval (point g z) H =
   awu (g z)*(slice H 1 0).eval (seed z)+(slice H 0 0).eval (seed z):=by
 have hs:∀d∈H.support,npM d∈({(1,0),(0,0)}:Finset (ℕ×ℕ)):=by
  intro d hd
  have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
  simp only[npM,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
 rw[point,npJ _ hs]
 simp
theorem Input.npN(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  (hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)(hm:degreeOf 2 H<p)
  (he:1≤a8L H)(hh:a6y g Γ H):
  Γ.card<7*a8L H:=by
 refine h.m6u hΓ he (npY H 1 0) (npY H 0 0) ?_ ?_
 · obtain⟨d,hd⟩:=support_nonempty.mpr hn
   have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
   have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
   have hc:=npZ hm hd
   rw[show d 1=0 by omega] at hc
   rcases show d 0=1∨d 0=0 by omega with h₀|h₀
   · exact .inl (h₀ ▸ hc)
   · exact .inr (h₀ ▸ hc)
 · intro z hz
   rw[←npI hu hv]
   exact hh z hz
end
end
end ghP
end
/- QuartzValue -/
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (dTi ge9)
open geU (gft gfu)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def toBase:Law →+* bdH:=MvPolynomial.map gft.symm.toRingHom
def m6G(g:a5j)(z:K):Fin 4→a6N:= ![awu (g z),0,0,seed z]
theorem toBase_support(H:Law):(toBase H).support=H.support:=
 support_map_of_injective _ gft.symm.toRingHom.injective
theorem toBase_ne{H:Law}(h:H≠0):toBase H≠0:=by
 rw[←support_nonempty,toBase_support]
 exact support_nonempty.mpr h
theorem toBase_degree(H:Law)(i:Fin 4):degreeOf i (toBase H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point(g:a5j)(z:K):
  gft.symm.toRingHom ∘ m6G g z=ggX value g z:=by
 funext i
 apply gft.injective
 change gft (gft.symm _)=_
 rw[AlgEquiv.apply_symm_apply]
 fin_cases i
 · exact(gfu _).symm
 · exact(map_zero gft).symm
 · exact(map_zero gft).symm
 · change seed z=gft
    (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L z)))
   rw[gfu,RatFunc.algebraMap_C]
   rfl
theorem toBase_eval(h:Input r g t B V F a w)(H:Law)(z:K)
  (hv:eval (m6G g z) H=0):
  eval (gg1 value _ (npK h) z) (toBase H)=0:=by
 rw[npL,←toBase_point,toBase,←map_eval,hv,map_zero]
end Curve
open ghP.Curve
variable{H:Law}{d e l R:ℕ}
theorem Input.npT(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hp0:1≤l)
  (hl:d≤l+1)(hdp:d<bb9)
  (heps:1000*dTi 178363 (131071+(B.natDegree-a)) (l,0,0,0)<129*bb9)
  (hk:ge9 178363 (131071+(B.natDegree-a)) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (m6G g z) H=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have ht:(model r (B.natDegree-a)).gfZ≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 have h₁':=(toBase_degree H 1).trans h₁
 have h₂':=(toBase_degree H 2).trans h₂
 have hd':=(toBase_degree H 0).le.trans hd
 have he':=(toBase_degree H 3).le.trans he
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 exact nqa _ (npK h) (by simp[model]) ht hΓ (toBase_ne hp)
  h₁' h₂' hd' he' hp0 hl hdp (by rw[hm];exact heps) (by rw[hm];exact hk)
  (fun z hz=>toBase_eval h H z (hv z hz))
theorem Input.m6J(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hlo:2≤d)(hhi:d≤448)
  (hv:∀z∈Γ,eval (m6G g z) H=0):
  10000*Γ.card≤10000*d+10000*e+89000*(d-1)*e:=by
 have hb:=h.upper
 obtain⟨heps,hk⟩:=np9 (d:=d-1) (k:=131071+(B.natDegree-a))
  (by omega) (by omega)
 exact h.npT hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
  heps hk hv
end ghP
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
noncomputable section
namespace ghP
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
abbrev nqc:=Fin 4 →₀ ℕ
def reindex(H:Law)(S:Finset nqc)(f:nqc→nqc):Law:=
 ∑d∈S,monomial (f d) (H.coeff d)
variable{H:Law}{S:Finset nqc}{f:nqc→nqc}{d:nqc}{i:Fin 4}{k:ℕ}
theorem nqm(hf:Set.InjOn f S)(hd:d∈S):
  (reindex H S f).coeff (f d)=H.coeff d:=by
 rw[reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro u hu hne
 rw[coeff_monomial,ite_eq_right (fun he=>hne (hf hu hd he))]
theorem nqp(hf:Set.InjOn f S)(hd:d∈S)(hh:d∈H.support):
  reindex H S f≠0:=by
 have hc:=nqm (H:=H) hf hd
 intro hz
 simp only[hz,AddMonoidAlgebra.coeff_zero] at hc
 exact(mem_support_iff.mp hh) hc.symm
theorem nqn(hc:∀d∈S,f d i≤k):degreeOf i (reindex H S f)≤k:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro u hu
 unfold reindex at hu
 obtain⟨d,hd,he⟩:=mem_biUnion.mp (support_sum hu)
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton] at he
   exact he ▸ hc d hd
theorem nqo(H:Law)(S:Finset nqc)(f:nqc→nqc)(P:Fin 4→a6N):
  eval P (reindex H S f) =
   ∑d∈S,H.coeff d*(P 0^f d 0*P 1^f d 1*P 2^f d 2*P 3^f d 3):=by
 rw[reindex,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
def nqe(d:nqc):nqc:=
 Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 3 (tag d)
@[simp] theorem nqf (d:nqc):nqe d 0=d 0:=by simp[nqe]
@[simp] theorem nqg (d:nqc):nqe d 1=d 1:=by simp[nqe]
@[simp] theorem nqh (d:nqc):nqe d 2=0:=by simp[nqe]
@[simp] theorem nqi (d:nqc):nqe d 3=tag d:=by simp[nqe]
def pack(H:Law):Law:=reindex H H.support nqe
theorem a8w(hm:degreeOf 2 H<p)(hn:H≠0):pack H≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 refine nqp ?_ hd hd
 intro u hu v hv he
 have hs (j:Fin 4):=DFunLike.congr_fun he j
 have h₀:=hs 0
 have h₁:=hs 1
 have h₃:=hs 3
 simp only[nqf,nqg,nqi] at h₀ h₁ h₃
 exact np2 (i:=v 0) (j:=v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
  (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem nqj(H:Law):degreeOf 0 (pack H)≤degreeOf 0 H:=by
 refine nqn fun d hd=> ?_
 rw[nqf]
 exact le_degreeOf_of_mem_support 0 hd
theorem nqk(H:Law):degreeOf 1 (pack H)≤degreeOf 1 H:=by
 refine nqn fun d hd=> ?_
 rw[nqg]
 exact le_degreeOf_of_mem_support 1 hd
theorem a8s(H:Law):degreeOf 2 (pack H)=0:=by
 exact Nat.eq_zero_of_le_zero (nqn fun d _=>(nqh d).le)
theorem a8t(H:Law):degreeOf 3 (pack H)≤a8L H:=by
 refine nqn fun d hd=> ?_
 rw[nqi]
 exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
  (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem a8u(H:Law)(u v:a6N)(z:K):
  eval ![u,v,0,seed z] (pack H)=eval ![u,v,seed z,seed (σ z)] H:=by
 rw[pack,nqo,eval_eq' _ H]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four,nqf,nqg,nqh,nqi,pow_zero,mul_one]
 change H.coeff d*(u^d 0*v^d 1*seed z^tag d) =
  H.coeff d*(u^d 0*v^d 1*seed z^d 2*seed (σ z)^d 3)
 rw[npU,tag,pow_add,pow_mul,mul_assoc (u^d 0*v^d 1)]
theorem nql(hv:degreeOf 1 H=0)(g:a5j)(z:K):
  eval (Curve.m6G g z) (pack H)=eval (point g z) H:=by
 rw[Curve.m6G,a8u,eval_eq',eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have h:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
 rfl
theorem Input.h5F(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  {D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:a8L H≤E)(hlo:2≤D)(hhi:D≤448)
  (hh:a6y g Γ H):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.m6J hΓ (a8w hm hn)
  (Nat.eq_zero_of_le_zero ((nqk H).trans hv.le)) (a8s H)
  ((nqj H).trans hd) ((a8t H).trans he) hlo hhi ?_
 intro z hz
 rw[nql hv]
 exact hh z hz
end
/- QuartzTwist -/
section
variable{H:Law}{d:Fin 4 →₀ ℕ}{z:K}
theorem geM(hd:d∈H.support):d 0+d 1≤jetDegree H:=by
 have h:Finsupp.weight ![1,1,0,0] d≤jetDegree H:=Finset.le_sup hd
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
 simpa using h
def atom(H:Law)(i j:ℕ)(z:K):a6N:=(slice H i j).eval (seed z)
theorem nqd(H:Law)(i j:ℕ)(z:K):
  atom H i j z= ∑d∈npW H i j,H.coeff d *
   (seed z^d 2*seed (σ z)^d 3):=by
 simp only[atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
  pow_mul,npU]
end
end ghP
end
end
