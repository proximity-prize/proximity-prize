import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Scalar022
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open aaa
noncomputable section
namespace ce2.Factors
open aaa.Factors
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem aEX(ι:E →+* L)(H:MvPolynomial Coord E):
  (MvPolynomial.map ι H).totalDegree=H.totalDegree:=by
 rw[totalDegree,totalDegree,support_map_of_injective _ ι.injective]
theorem aEY(ι:E →+* L)(H:MvPolynomial Coord E):
  idx (MvPolynomial.map ι H)=idx H:=by
 unfold idx weightedTotalDegree
 rw[support_map_of_injective _ ι.injective]
theorem aE3(h:TypeCap H b u)(hp:TypeCap P n m)
  (hd:P∣ρ H)(hn:¬Prime (ρ H)):
  2*n≤b∧2*m≤u ∧
   ∃Q:MvPolynomial Coord L,TypeCap Q n m∧Q∣ρ H∧ ¬P∣Q:=by
 obtain⟨g,hg⟩:=aCr h.prime hp.prime hd hn
 have hq:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp.prime
 have ht:TypeCap (twist g P) n m:=⟨hq,
  (aEX g.toRingEquiv.toRingHom P).trans hp.degree,
  (aEY g.toRingEquiv.toRingHom P).trans hp.index⟩
 have h₀:=Covers.base hd g
 have hc:=hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
 have hr:=hc.mul_dvd hd h₀
 obtain⟨W,hw⟩:=hr
 have hl:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hw':W≠0:=right_ne_zero_of_mul (hw ▸ hl)
 have hp':=mul_ne_zero hp.prime.ne_zero hq.ne_zero
 have h₁:=(aEX (algebraMap E L) H).trans h.degree
 have h₂:=(aEY (algebraMap E L) H).trans h.index
 rw[hw,totalDegree_mul_of_isDomain hp' hw',
  totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
 rw[hw,idx,aia _ hp' hw',aia _ hp.prime.ne_zero hq.ne_zero,
  ←idx,←idx,hp.index,ht.index] at h₂
 exact⟨by omega,by omega,_,ht,h₀,hg⟩
theorem aEC(h:TypeCap H b u):
  ∃P:MvPolynomial Coord L,Prime P∧P∣ρ H:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hu:¬IsUnit (ρ H):=by
  intro hu
  exact h.degree_pos.ne' <| ((aEX (algebraMap E L) H).trans h.degree).symm.trans
   (isUnit_iff_totalDegree_of_isReduced.mp hu).2
 obtain⟨Q,hQ,hd⟩:=WfDvdMonoid.exists_irreducible_factor hu hn
 exact⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩
end
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open aaa.aeP
open abk.Protocol aeP
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {ι:K →+* E}{w:E}{d:Derivation ℤ E E}
def extended(L:Type)[Field L][Algebra E L](y:K→ Coord→E):=
 fun z=>aCf L (y z)
variable(L) in
theorem aEB(h:afR f ι w d y T 3 n):
  ∃D:Derivation ℤ L L,afR f ((algebraMap E L).comp ι)
   (algebraMap E L w) D (extended L y) T 3 n:=by
 have:=Algebra.FormallyEtale.of_isSeparable E L
 obtain⟨D,hD⟩:=abk.Polar.avC L d
 let j:=algebraMap E L
 refine⟨D,fun c=> ?_,?_,fun i hi=> ?_,fun a=> ?_,h.inside,?_,fun z hz=> ?_,
  fun z hz i hi=> ?_⟩
 · rw[RingHom.comp_apply,hD,h.constant,map_zero]
 · rw[hD,h.unit,map_one]
 · simpa only[map_add,map_natCast,map_one] using
    ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
 · simpa only[ak0,RingHom.comp_apply,map_sub] using
    ((map_ne_zero_iff j j.injective).mpr (h.ae6 a))
 · intro x hx z hz he
   exact h.values hx hz (j.injective he)
 · change algebraMap E L (y z 0)=_
   rw[h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
    Polynomial.map_map]
 change D (algebraMap E L (y z i))=algebraMap E L (y z _)
 rw[hD,h.aeW z hz i hi]
end
section
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open aaa.aeP hiding aCO
open abk.Protocol aeP Module
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {V:Submodule E (MvPolynomial Coord E)}{j w:ℕ}
theorem aEV(x:Coord→E)(H:MvPolynomial Coord E):
  around (aCf L x) (ρ H)=ρ (around x H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add H F ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X H i ih=>rw[map_mul,map_mul,ih,map_mul,map_mul];simp[around,aCf]
theorem aEW(h:H∈afE x j):ρ H∈afE (aCf L x) j:=by
 refine aku.mpr fun i hi=> ?_
 rw[aEV,coeff_map,aku.mp h i hi,map_zero]
def aEK(L:Type)[Field L][Algebra E L](V:Submodule E (MvPolynomial Coord E)):=
 Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V:Set (MvPolynomial Coord E)))
theorem aEN(h:aCN T y b w j V):
  aCN T (extended L y) b w j (aEK L V):=by
 refine⟨Submodule.span_le.mpr ?_,fun F hF z hz=> ?_⟩
 · rintro _ ⟨G,hG,rfl⟩
   exact Extension.frame _ (h.cap hG)
 have he:aEK L V≤(afE (extended L y z) j).restrictScalars L:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨G,hG,rfl⟩
  exact aEW (h.adO _ hG z hz)
 exact he hF
theorem aEI(V:Submodule E (MvPolynomial Coord E)):
  Box.aBu ⊥ V=finrank E V:=by
 apply(Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
 intro x y h
 exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
  ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
   (sub_eq_zero.mpr h))))
theorem aEM(L:Type)[Field L][Algebra E L](h:aCN T y b w j V):
  finrank E V≤finrank L (aEK L V):=by
 let _:=Submodule.finiteDimensional_of_le h.cap
 let _:=Submodule.finiteDimensional_of_le (aEN (L:=L) h).cap
 rw[←aEI,←aEI]
 exact Extension.rank bot_le (fun F hF=>Submodule.subset_span ⟨_,hF,rfl⟩)
def aET(L:Type)[Field L][Algebra E L]{σ:ℚ}(h:ce2.aeP.aCO T y b w n (fun _ _=>True) σ):
  ce2.aeP.aCO T (extended L y) b w n (fun _ _=>True) σ where
 aDZ j:=aEK L (h.aDZ j)
 proper j hj:=aEN (h.proper j hj)
 rows _ _:=fun F _=>Submodule.subset_span (show True from trivial)
 lower:=h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=>
  aEM L (h.proper j (mem_range.mp hj))))
theorem aFd(L:Type)[Field L][Algebra E L][IsGalois E L](g:ce2.aeP.Setup f y):
  Nonempty (ce2.aeP.Setup f (extended L y)):=by
 obtain⟨D,hD⟩:=aEB L g.jets
 exact⟨g.basis,g.rate,g.afn,_,_,D,hD,aET L g.abd⟩
end
section
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open aaa.aeP hiding aCO
open Extension aeP abk.Protocol
variable{c:L}{ℓ:L →ₗ[E] E}
 {I:Ideal (MvPolynomial Coord E)}{r t z w j:ℕ}
 {y:K→ Coord→E}{T:Finset K}
theorem aE8(ℓ:L →ₗ[E] E)(c:L):
  project ℓ (MvPolynomial.C c)=MvPolynomial.C (ℓ c):=by
 ext a
 rw[ahR,coeff_C,coeff_C]
 split_ifs<;>simp
theorem aFa(ℓ:L →ₗ[E] E)(x:Coord→E)(F:MvPolynomial Coord L):
  project ℓ (around (aCf L x) F)=around x (project ℓ F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[around,aE8]
 | add F G ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X F i ih=>
  have he:MvPolynomial.X i=ρ (MvPolynomial.X i):=(map_X ..).symm
  rw[map_mul,he,aBK,map_mul (around x),aEV,aBK,ih]
theorem aE9(h:F∈afE (aCf L x) j):
  project ℓ F∈afE x j:=by
 refine aku.mpr fun i hi=> ?_
 rw[←aFa,ahR,aku.mp h i hi,map_zero]
theorem aFj(ℓ:L →ₗ[E] E)(F:MvPolynomial Coord L):
  (project ℓ F).support⊆F.support:=by
 intro i hi
 rw[mem_support_iff,ahR] at hi
 exact mem_support_iff.mpr (fun h=>hi (by rw[h,map_zero]))
theorem apx(h:∀ℓ:L →ₗ[E] E,project ℓ F∈I):F∈I.map ρ:=by
 induction F using WellFounded.induction (measure (fun g:MvPolynomial Coord L=>
  g.support.card)).wf with
 | h F ih=>
  by_cases hF:F=0
  · rw[hF];exact Ideal.zero_mem _
  obtain⟨a,ha⟩:=support_nonempty.mpr hF
  obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
  let U:=F.coeff a•ρ (project ℓ F)
  have hu:U∈I.map ρ:=
   ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
  have hs:(F-U).support⊂F.support:=by
   constructor
   · intro i hi
     by_contra hn
     apply mem_support_iff.mp hi
     unfold U
     rw[coeff_sub,coeff_smul,coeff_map,ahR,
      notMem_support_iff.mp hn]
     simp
   intro he
   apply mem_support_iff.mp (he ha)
   unfold U
   rw[coeff_sub,coeff_smul,coeff_map,ahR,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
  have hh:F-U∈I.map ρ:=by
   refine ih _ (Finset.card_lt_card hs) ?_
   intro d
   unfold U
   rw[map_sub,aBL]
   exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
  exact(sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu
theorem aEL[IsGalois E L](h:aB4 D T y b w r t z):
  aB4 (ρ D) T (extended L y) b w r t z:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
 refine⟨hn,h.degree.trans_eq (aEX _ _).symm,h.index.trans_eq
  (aEY _ _).symm,fun {j F} hF hc=> ?_⟩
 rw[←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
 apply apx
 intro ℓ
 apply Ideal.mem_span_singleton.mpr
 obtain⟨h₁,h₂⟩:=flat.azZ.mp hF
 exact h.divides (flat.azZ.mpr
  ⟨h₁.via (aFj ℓ F),h₂.via (aFj ℓ F)⟩)
  (fun x hx=>aE9 (hc x hx))
end
section
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open aaa.aeP hiding aCO
open aeP abk.Protocol
variable[Infinite E][Infinite L][IsSepClosed L][CharP L 2130706433][CharP E 2130706433]
 {f:Family}{y:K→ Coord→E}{T:Finset K}
theorem active(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hx:pderiv 3 H≠0):3∈P.vars:=by
 have hm:pderiv 3 (ρ H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
 by_contra hn
 have hv:=pderiv_eq_zero_of_notMem_vars hn
 apply afh hm
 apply Ideal.mem_span_singleton.mpr
 apply aB8 hH hp hd
 intro g
 obtain⟨R,hr⟩:=Covers.base hd g
 have he:pderiv 3 (twist g P)=0:=by
  rw[twist,mapEquiv_apply,pderiv_map,hv,map_zero]
 rw[hr,pderiv_mul,he,zero_mul,zero_add]
 exact dvd_mul_right ..
theorem accessible(hp:Prime P)(hd:pderiv 3 P≠0):
  Accessible (Ideal.span {P}):=by
 obtain⟨x,hx⟩:=Projection.aBU hp hd
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
  inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap L L) P=P:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact hx
theorem full(h:ce2.aeP.Full f y H b u T)(hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b):
  ce2.aeP.Full f (extended L y) P n m T:=by
 have h₀:=h.small
 exact⟨⟨hp,h.inside,h.nonempty,fun x hx=>aCG h.prime hp.prime hd (h.afN x hx)⟩,
  active h.prime hp.prime hd h.derivative,by omega⟩
theorem aFp(h:ce2.aeP.Full f y H b u T)(g:ce2.aeP.Setup f y)
  (hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b)(hq:TypeCap Q n m)(hq':Q∣ρ H)(he:¬P∣Q):
  (T.card:ℚ)≤ce2.aeP.discard n m:=by
 obtain⟨g'⟩:=aFd L g
 exact(full h hp hd hl).intersection g' (aCi.mpr ⟨hq.degree.le,hq.index.le⟩) he
  (fun z hz=>aCG h.prime hq.prime hq' (h.afN z hz))
end
end ce2.Factors
namespace ce2.aeP
open aaa.aeP hiding aCO
open aaa.aae
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open aaa.Factors
open Factors
structure aEl where
 c:ℕ
 r:ℕ
 t:ℕ
 z:ℕ
 aEO:List ℕ
deriving DecidableEq
namespace aEl
variable{W:aEl}
def agx(W:aEl)(u:ℕ):=W.c*u*100000000000
-- Only the two high-degree primary windows use the larger incidence threshold.
def tJ2:aEl:=⟨2499,0,0,0,[16,13,8]⟩
def tJ3(W:aEl)(b u:ℕ):=
 if W=tJ2∧98≤b∧(u=7∨u=8) then 2600*u*100000000000 else W.agx u
theorem tJ5(W:aEl)(b u:ℕ):W.agx u≤W.tJ3 b u:=by
 unfold tJ3
 split
 · rename_i h
   rw[h.1]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right u (by decide:2499≤2600))
 exact le_rfl
theorem tJ4(W:aEl)(u:ℕ){b d:ℕ}(h:b≤d):
  W.tJ3 b u≤W.tJ3 d u:=by
 unfold tJ3
 split
 · rename_i ha
   rw[if_pos ⟨ha.1,ha.2.1.trans h,ha.2.2⟩]
 exact W.tJ5 d u
def limit(W:aEl)(u:ℕ):=W.aEO[u-3]?.getD 0
def width(W:aEl)(_u:ℕ)(_hit:Bool):=99-W.r
def tJ6(_W:aEl)(u:ℕ)(hit:Bool):=
 if hit then 2*(u-2)+1 else 2*u-1
def aEh(W:aEl)(b u:ℕ):=
 3≤u∧u≤3*b∧b+W.r≤99∧u+W.t≤40
structure aEg(W:aEl):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤40 →
  ∀hit:Bool,W.tJ6 u hit<2*(W.width u hit-1) ∧
  ce2.aae.aFb (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.tJ6 u hit) hit<W.agx u
 aEP:∀b u,W.aEh b u→ W.limit u<b →
  aEf b u W.r W.t W.z (W.tJ3 b u)
 aEG:∀b u,3≤u→u≤3*b→2*b+W.r≤99→2*u+W.t≤40 →
  discard b u<W.agx (2*u)∨aEk b u W.r W.t W.z (W.agx (2*u))
theorem aE6(W:aEl)(hu:u≤v):W.agx u≤W.agx v:=
 Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
theorem aE5(W:aEl)(u v:ℕ):W.agx (u+v)=W.agx u+W.agx v:=by
 unfold agx
 ring
theorem aEg.positive(h:aEg W)(hu:0<u):0<W.agx u:=by
 have:=h.rate
 unfold agx
 positivity
theorem aEg.full(h:aEg W)(g:Concrete k f y)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤99)(hw:u+W.t≤40)(hx:W.agx u≤T.card)
  :
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 let hit:=decide ((2:Coord)∈H.vars)
 have hb':b≤W.width u hit:=by unfold width;omega
 have hmiss:hit=false→2∉H.vars:=fun e=>of_decide_eq_false e
 obtain⟨h₁,h₂⟩:=h.project u hu hw hit
 refine h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.apx (hit:=hit) g hF hm hu hn hmiss
  hb' (by unfold width;omega) h₁ ?_))
 intro i _ ha hi
 unfold tJ6
 split
 · rename_i e
   have hl:=ha 2 (of_decide_eq_true e)
   have h2:2≤ i.val:=hl
   omega
 omega
end aEl
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open aaa.Factors
open Factors
namespace aEl.aEg
variable{W:aEl}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
theorem ayS(h:W.aEg)(g:Setup f y)(hh:Full f y H b u T)
  (hp:aB4 D f.aaR y 148213 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤99)(hw:u+W.t≤40)(hx:W.agx u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=ce2.Factors.aEC (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=ce2.Factors.aE3 hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.aE6 hu').trans hx
 rcases h.aEG _ _ hg.low ht.aCp (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (ce2.Factors.aFp hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=ce2.Factors.aFd L g
 have hd' (x) (h₀:x∈T):eval (ce2.Factors.extended L y x) (ρ D)≠0:=by
  rw[ce2.Factors.extended,aCd]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (ce2.Factors.aEL hp) hd'
  (ce2.Factors.accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.aEg)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:aB4 D f.aaR y 148213 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤99)(hw:u+W.t≤40)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hbid:W.tJ3 b u≤T.card)
  :
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hx:=(W.tJ5 b u).trans hbid
 have hf:=h.full g hF hm hh hu hb hw hx
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.ayS (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hbid.not_gt (hf.aEm g hp hd ha hF hm (by omega) ((h.positive hu).trans_le (W.tJ5 b u))
  (h.aEP _ _ ⟨hf.low,hh.aCp,hb,hw⟩ hn))
end aEl.aEg
end
end ce2.aeP
section
namespace ce2.Raw
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem aEo:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem ajp(h:H≠0):toE H≠0:=(map_ne_zero_iff _ aEo).mpr h
theorem ahK(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem ajn(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,ahK]
def index(H:MvPolynomial Coord (Polynomial k)):=weightedTotalDegree Fin.val H
theorem ajo(H:MvPolynomial Coord (Polynomial k)):
  idx (toE H)=index H:=by
 unfold idx index weightedTotalDegree
 rw[ahK]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem aER(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (ajp h.ne_zero)).mp hp
theorem aEQ(h:Prime H)(hd:0<H.totalDegree):
  toE H∣toE F↔H∣F:=by
 have hc:=IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton] at hc
 rw[←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
 rfl
end ce2.Raw
end
end
