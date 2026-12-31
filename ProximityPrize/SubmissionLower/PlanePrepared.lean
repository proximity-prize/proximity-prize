import ProximityPrize.SubmissionLower.PlaneTwist
import ProximityPrize.SubmissionLower.QuadCompress
import ProximityPrize.SubmissionLower.QuadStrongFocus

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad.Dense
open Finset IsLocalRing Aster71.Plane.QuadTaylor
open scoped Classical
variable{k Φ:Type} [Field k][Field Φ]
local notation "pc" => Polynomial.C

def Rows(ν:Polynomial k →+* Φ)(U V:Polynomial Φ)(P:Form k):Prop:=
 ∃L:ℕ→ℕ→ℕ→ Polynomial k,
  (∀(D:Type)[CommRing D](μ:Polynomial k →+* D)(x y v:D),
   MvPolynomial.eval₂Hom μ ![y,v,x] (restore P) =
    ∑b∈range 31,v^b*(∑a∈range 86,y^a * ∑j∈range 360,μ (L a b j)*x^j)) ∧
  ∀a<86, ∀b<31,Pencil U V (stripe ν (L a b))

def Reach(ν:Polynomial k →+* Φ)(P Q:Form k):Prop:=
 ∃y v w:Φ,Function.Injective
   (MvPolynomial.eval₂Hom ν ![y,v,w]:MvPolynomial (Fin 3) (Polynomial k) →+* Φ) ∧
  ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z:K),
   let μ:Aux k →+* K:=MvPolynomial.eval₂Hom (ρ.comp ν) ![ρ y,ρ v,z]
   μ (restore Q)≠0∧μ (restore P)=ρ w*μ (restore Q)

def Prepared(P Q:Form k):Prop:=
 ∀ξ:k, ∃(Φ:Type) (_:Field Φ) (ν:Polynomial k →+* Φ)
  (R:ValuationSubring Φ)(κ:k →+* ResidueField R)(U V:Polynomial R),
  (∀p:Polynomial k,ν p∈R∧ ∀q:R,(q:Φ)=ν p→ residue R q=κ (p.eval ξ)) ∧
  U.map (residue R)≠0∧(U.map (residue R)).natDegree≤359 ∧
  (V.map (residue R)).natDegree≤359∧Reach ν P Q ∧
  ∀J∈({P,Q}:Set (Form k)),
   Rows ν (U.map R.subtype) (V.map R.subtype) J ∧
   PencilRows κ ξ (U.map (residue R)) (V.map (residue R)) J
-- GENERATE

open Polynomial PencilDescent in
private theorem ready_left{κ:Type} [Field κ](R:ValuationSubring Φ)(ρ:R →+* κ)
  (P Q:Polynomial Φ)(hp:P≠0):
  ∃U V:Polynomial R,U.map (residue R)≠0 ∧
   (U.map ρ).natDegree≤ max P.natDegree Q.natDegree ∧
   (V.map ρ).natDegree≤ max P.natDegree Q.natDegree ∧
   (∀F:Polynomial Φ,Pencil P Q F→ Pencil (U.map R.subtype) (V.map R.subtype) F) ∧
   ∀F:Polynomial R,Pencil P Q (F.map R.subtype)→ Pencil (U.map ρ) (V.map ρ) (F.map ρ):=by
 obtain⟨U,q,_,hP,hu,hd⟩:=PencilDescent.normalize R hp
 obtain⟨V,t,l,hQ,hv,he⟩:=second R U Q hu
 refine⟨U,V,hu,natDegree_map_le.trans (hd.trans (le_max_left _ _)),
  natDegree_map_le.trans (he.trans (max_le_max hd le_rfl)),?_,?_⟩
 · rintro F ⟨a,b,c,h⟩
   refine⟨a*q^2+b*q*l+c*l^2,b*q*t+c*(t*l+l*t),c*t^2,?_⟩
   rw[h,hP,hQ]
   simp only[C_add,C_mul,C_pow]
   ring
 rintro F ⟨a,b,c,h⟩
 apply descend R ρ U V hu hv F
 refine⟨a*q^2+b*q*l+c*l^2,b*q*t+c*(t*l+l*t),c*t^2,?_⟩
 rw[h,hP,hQ]
 simp only[C_add,C_mul,C_pow]
 ring


open Polynomial in
private theorem ready_pair(R:ValuationSubring Φ)(Z W:Polynomial Φ):
  ∃U V:Polynomial R,U.map (residue R)≠0 ∧
   (U.map (residue R)).natDegree≤ max Z.natDegree W.natDegree ∧
   (V.map (residue R)).natDegree≤ max Z.natDegree W.natDegree ∧
   (∀F:Polynomial Φ,Pencil Z W F→ Pencil (U.map R.subtype) (V.map R.subtype) F) ∧
   ∀F:Polynomial R,Pencil Z W (F.map R.subtype)→ Pencil (U.map (residue R)) (V.map (residue R)) (F.map (residue R)):=by
 by_cases hU:Z=0
 · by_cases hV:W=0
   · subst Z W
     refine⟨1,0,by simp,by simp,by simp,?_,?_⟩
     · rintro F ⟨a,b,c,hf⟩
       exact⟨0,0,0,by simp[hf]⟩
     rintro F ⟨a,b,c,h⟩
     have hf:F=0:=by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      simpa using h
     exact⟨0,0,0,by simp[hf]⟩
   obtain⟨P,Q,hu,hP,hQ,h,h'⟩:=ready_left R (residue R) W Z hV
   rw[max_comm]
   refine⟨P,Q,hu,hP,hQ,?_,?_⟩
   · rintro F ⟨a,b,c,hf⟩
     exact h F ⟨c,b,a,by rw[hf];ring⟩
   rintro F ⟨a,b,c,hf⟩
   exact h' F ⟨c,b,a,by rw[hf];ring⟩
 exact ready_left R (residue R) Z W hU

section
open Polynomial
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}{U V:Polynomial Φ}
private theorem coeff_band(m i:ℕ)(a:ℕ→Φ):
  (∑j∈range m,C (a j)*Polynomial.X^j).coeff i =
   if i< m then a i else 0:=by
 simp[finsetSum_coeff,coeff_C_mul,coeff_X_pow,eq_comm]

private theorem differentiate_band(ν:Polynomial k →+* Φ)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative)
  (P:ℕ→ Polynomial k)(m n:ℕ)
  (hp:Pencil U V (∑j∈range m,C (ν (P j))*Polynomial.X^j)):
  Pencil U V (∑j∈range m,C (ν ((derivative^[n]) (P j)))*Polynomial.X^j):=by
 induction n with
 | zero=>exact hp
 | succ n ih=>
  refine ih.differentiate hU hV ?_
  intro i
  rw[coeff_band,coeff_band]
  split
  · rw[hd,Function.iterate_succ_apply']
  exact(map_zero _).symm

private theorem ready_specialize(β:k)(ν:Polynomial k →+* Φ)(hi:Function.Injective ν)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R)
   (A B:Polynomial R),
   (∀p:Polynomial k,ν p∈R∧ ∀q:R,(q:Φ)=ν p→ residue R q=ι (p.eval β)) ∧
   A.map (residue R)≠0 ∧
   (A.map (residue R)).natDegree≤ max U.natDegree V.natDegree ∧
   (B.map (residue R)).natDegree≤ max U.natDegree V.natDegree ∧
   (∀p:Polynomial Φ,Pencil U V p→ Pencil (A.map R.subtype) (B.map R.subtype) p) ∧
   ∀(P:ℕ→ Polynomial k) (m n:ℕ),(n.factorial:k)≠0 →
    Pencil U V (∑j∈range m,C (ν (P j))*Polynomial.X^j) →
    Pencil (A.map (residue R)) (B.map (residue R)) ((∑j∈range m,C ((taylor β (P j)).coeff n)*Polynomial.X^j).map ι):=by
 obtain⟨R,ι,hι⟩:=at_point_embedding β ν hi
 obtain⟨A,B,ha,hu,hv,hw,hs⟩:=ready_pair R U V
 refine⟨R,ι,A,B,hι,ha,hu,hv,hw,?_⟩
 intro P m n hn hp
 let a (j:ℕ):=(derivative^[n]) (P j)
 let r (j:ℕ):R:=⟨ν (a j),(hι (a j)).1⟩
 have h:Pencil (A.map (residue R)) (B.map (residue R))
   ((∑j∈range m,C (r j)*Polynomial.X^j).map (residue R)):=by
  apply hs
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
   Polynomial.map_X]
  exact differentiate_band ν hU hV hd P m n hp
 have ht (j:ℕ):residue R (r j) =
   ι ((n.factorial:k)*(taylor β (P j)).coeff n):=by
  rw[(hι (a j)).2 (r j) rfl]
  unfold a
  rw[←factorial_smul_hasseDeriv]
  simp[LinearMap.smul_apply,eval_smul,nsmul_eq_mul,taylor_coeff]
 have he:
   (∑j∈range m,C ((taylor β (P j)).coeff n)*Polynomial.X^j).map ι =
   C (ι ((n.factorial:k)⁻¹)) *
    (∑j∈range m,C (r j)*Polynomial.X^j).map (residue R):=by
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
   Polynomial.map_X,mul_sum]
  refine sum_congr rfl fun j hj=> ?_
  rw[ht,←mul_assoc,←C_mul,←map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
 rw[he]
 exact h.scale _


end
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]

local notation "ν" => algebraMap (Polynomial k) E
variable[Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}

local notation "ξ" => algebraMap E Φ

open IsLocalRing

local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem prepare[CharP k 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hy':δ (φ (X 0))=φ (X 1))(hv':δ (φ (X 1))∉F)
  {P Q:Form k}(hbox:∀J∈({P,Q}:Set (Form k)),Boxed J 85 30 359)
  (hp:Marked φ U V P)(hq:Marked φ U V Q)(hR:Reach κ P Q)
  (hU':U.natDegree≤359)(hV':V.natDegree≤359):Prepared P Q:=by
 intro β
 have hi:Function.Injective κ:=
  (algebraMap E Φ).injective.comp (IsFractionRing.injective ..)
 obtain⟨R,ι,A,B,hι,ha,hu,hv₁,hw,hs⟩:=ready_specialize β κ hi hU hV hd
 have hub:=max_le hU' hV'
 refine⟨Φ,inferInstance,κ,R,ι,A,B,hι,ha,hu.trans hub,hv₁.trans hub,hR,?_⟩
 intro J hJ'
 have hp':Marked φ U V J:=by
  rcases hJ' with rfl | h
  · exact hp
  rw[show J=Q from h]
  exact hq
 obtain⟨L,hL,hJ⟩:=form_grid J (hbox _ hJ')
 have hcap (p:Polynomial k):κ p∈F:=hc _
 have haux:Pencil U V (pack (φ (X 1)) (fun b=>
   pack (φ (X 0)) (fun a=>stripe κ (L a b)) 85) 30):=by
  have hx:=hJ (Polynomial Φ) (Polynomial.C.comp κ) Polynomial.X (pc (φ (X 0))) (pc (φ (X 1)))
  unfold Marked at hp'
  rw[clockGrid,hx] at hp'
  simpa only[pack,stripe,←map_pow,RingHom.comp_apply] using hp'
 have hl:=Pencil.levels κ L hU hV hd hcap hy hv hy' hv' haux
 refine⟨⟨L,hJ,fun a ha b hb=>hw _ (hl a ha b hb)⟩,L,hL,?_⟩
 intro a ha b hb n hn
 refine hs (L a b) 360 n ?_ (hl a ha b hb)
 clear * - hn
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  apply mul_ne_zero _ (ih (by omega))
  rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
  exact fun h=>(show n+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)


end Aster71.Plane.Quad.Dense
