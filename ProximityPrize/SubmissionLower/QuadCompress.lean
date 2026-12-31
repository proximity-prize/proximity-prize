import ProximityPrize.SubmissionLower.QuadRead
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import ProximityPrize.SubmissionLower.QuadLayer
import ProximityPrize.SubmissionLower.QuadClear
import ProximityPrize.SubmissionLower.QuadStrong
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Quad
section
set_option linter.all false
section
open Polynomial IsLocalRing Finset
variable{Φ κ:Type} [Field Φ][Field κ]
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
namespace PencilDescent

theorem normalize(R:ValuationSubring Φ){P:Polynomial Φ}(hp:P≠0):
  ∃(U:Polynomial R) (q:Φ),q≠0 ∧
   P=C q*U.map R.subtype∧U.map (residue R)≠0∧U.natDegree≤P.natDegree:=by
 classical
 obtain⟨j,hj,hj'⟩:=P.support.exists_max_image (fun i=>R.valuation (P.coeff i))
  (support_nonempty.mpr hp)
 let q:=P.coeff j
 have hq:q≠0:=mem_support_iff.mp hj
 have hu:C q⁻¹*P∈lifts R.subtype:=by
  refine(lifts_iff_coeff_lifts _).mpr fun i=> ?_
  rw[coeff_C_mul]
  by_cases hi:i∈P.support
  · obtain⟨a,ha⟩:=(R.valuation_le_iff (P.coeff i) q).mp (hj' i hi)
    refine⟨a,?_⟩
    change (a:Φ)=q⁻¹*P.coeff i
    rw[←ha,mul_comm (a:Φ),←mul_assoc,inv_mul_cancel₀ hq,one_mul]
  · refine⟨0,?_⟩
    rw[notMem_support_iff.mp hi,mul_zero]
    exact map_zero _
 obtain⟨U,hU⟩:=(mem_lifts _).mp hu
 refine⟨U,q,hq,?_,?_,?_⟩
 · rw[hU,←mul_assoc,←C_mul,mul_inv_cancel₀ hq,C_1,one_mul]
 · have hjU:U.coeff j=1:=by
    apply(show Function.Injective R.subtype from Subtype.val_injective)
    rw[←coeff_map,hU,coeff_C_mul,map_one]
    exact inv_mul_cancel₀ hq
   intro he
   have:=congrArg (fun p:Polynomial (ResidueField R)=>p.coeff j) he
   simp[coeff_map,hjU] at this
 · rw[←natDegree_map_eq_of_injective
     (show Function.Injective R.subtype from Subtype.val_injective) U,hU]
   exact natDegree_C_mul_le _ _

private theorem independent_lt{U V:Polynomial κ}(hU:U≠0)(hV:V≠0)
  (hlt:V.natDegree<U.natDegree){c d e:κ}
  (h:C c*U^2+C d*U*V+C e*V^2=0):c=0∧d=0∧e=0:=by
 have hc:c=0:=by
  by_contra hne
  rw[add_assoc] at h
  have he:=eq_neg_of_add_eq_zero_left h
  have hd:=congrArg natDegree he
  rw[natDegree_C_mul hne,natDegree_pow,natDegree_neg] at hd
  have hle:=natDegree_add_le (C d*U*V) (C e*V^2)
  have hm:=natDegree_mul_le (p:=C d*U) (q:=V)
  have h₁:=natDegree_C_mul_le d U
  have h₂:=natDegree_C_mul_le e (V^2)
  rw[natDegree_pow] at h₂
  omega
 subst c
 have hr:(C d*U+C e*V)*V=0:=by
  simpa[add_mul,pow_two,mul_assoc] using h
 have he:=(mul_eq_zero.mp hr).resolve_right hV
 have hd:d=0:=by
  by_contra hne
  have hn:=congrArg natDegree (eq_neg_of_add_eq_zero_left he)
  rw[natDegree_C_mul hne,natDegree_neg] at hn
  exact hlt.not_ge (hn.trans_le (natDegree_C_mul_le e V))
 subst d
 have he':C e*V=0:=by simpa using he
 exact⟨rfl,rfl,C_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hV)⟩

theorem independent{U V:Polynomial κ}(hU:U≠0)(hV:V≠0)
  (hdeg:U.natDegree≠V.natDegree){c d e:κ}
  (h:C c*U^2+C d*U*V+C e*V^2=0):c=0∧d=0∧e=0:=by
 rcases lt_or_gt_of_ne hdeg with hlt|hlt
 · have h':C e*V^2+C d*V*U+C c*U^2=0:=by
    rw[←h]
    ring
   obtain⟨he,hd,hc⟩:=independent_lt hV hU hlt h'
   exact⟨hc,hd,he⟩
 exact independent_lt hU hV hlt h

private theorem scale_or_mem(R:ValuationSubring Φ)(x:Fin 3→Φ):
  (∀i,x i∈R)∨ ∃(u:R)(y:Fin 3→R),residue R u=0 ∧
   (∀i,R.subtype (y i)=R.subtype u*x i)∧ ¬(∀i,residue R (y i)=0):=by
 classical
 by_cases hall:∀i,x i∈R
 · exact Or.inl hall
 obtain⟨k,hk⟩:=not_forall.mp hall
 obtain⟨j,_,hj⟩:=Finset.univ.exists_max_image (fun i=>R.valuation (x i)) univ_nonempty
 have hq:1<R.valuation (x j):=
  lt_of_lt_of_le (lt_of_not_ge (mt (R.valuation_le_one_iff _).mp hk)) (hj k (mem_univ _))
 have hq':x j≠0:=by
  intro he
  rw[he,map_zero] at hq
  exact not_lt_of_ge zero_le_one hq
 obtain⟨u,hu⟩:=(R.valuation_le_iff 1 (x j)).mp (by rw[map_one];exact hq.le)
 choose y hy using fun i=>(R.valuation_le_iff (x i) (x j)).mp (hj i (mem_univ i))
 refine Or.inr ⟨u,y,?_,?_,?_⟩
 · refine(residue_eq_zero_iff _).mpr ((R.valuation_lt_one_iff _).mpr ?_)
   refine lt_of_le_of_ne (R.valuation_le_one u) fun h=> ?_
   have hm:=congrArg R.valuation hu
   rw[map_mul,h,one_mul,map_one] at hm
   exact hq.not_ge hm.le
 · intro i
   change (y i:Φ)=(u:Φ)*x i
   rw[←hy i,mul_comm (y i:Φ),←mul_assoc,hu,one_mul]
 · intro h
   have hj':y j=1:=by
    apply Subtype.ext
    change (y j:Φ)=1
    exact mul_right_cancel₀ hq' ((hy j).trans (one_mul _).symm)
   have:=h j
   rw[hj',map_one] at this
   exact one_ne_zero this

theorem descend(R:ValuationSubring Φ)(ρ:R →+* κ)
  (U V:Polynomial R)(hu:U.map (residue R)≠0)
  (hv:V=0∨(V.map (residue R)≠0 ∧
   (U.map (residue R)).natDegree≠(V.map (residue R)).natDegree))
  (F:Polynomial R)(hf:Pencil (U.map R.subtype) (V.map R.subtype) (F.map R.subtype)):
  Pencil (U.map ρ) (V.map ρ) (F.map ρ):=by
 classical
 obtain⟨x,hx,hx'⟩:∃x:Fin 3→Φ,
   F.map R.subtype=C (x 0)*(U.map R.subtype)^2 +
    C (x 1)*(U.map R.subtype)*(V.map R.subtype)+C (x 2)*(V.map R.subtype)^2 ∧
   (V=0→x 1=0∧x 2=0):=by
  obtain⟨a,b,c,h⟩:=hf
  by_cases he:V=0
  · subst V
    exact⟨![a,0,0],by simpa using h,fun _=>⟨rfl,rfl⟩⟩
  exact⟨![a,b,c],h,fun h'=>(he h').elim⟩
 rcases scale_or_mem R x with h|⟨u,y,hu',hy,hy'⟩
 · let c (i:Fin 3):R:=⟨x i,h i⟩
   have he:F=C (c 0)*U^2+C (c 1)*U*V+C (c 2)*V^2:=by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C]
    exact hx
   refine⟨ρ (c 0),ρ (c 1),ρ (c 2),?_⟩
   rw[he]
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C]
 have he:C u*F=C (y 0)*U^2+C (y 1)*U*V+C (y 2)*V^2:=by
  apply Polynomial.map_injective R.subtype Subtype.val_injective
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
   hx,hy,C_mul]
  ring
 have hz:=congrArg (Polynomial.map (residue R)) he.symm
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
  hu',C_0,zero_mul] at hz
 exfalso
 apply hy'
 have hzero:residue R (y 0)=0∧residue R (y 1)=0∧residue R (y 2)=0:=by
  rcases hv with h|⟨hne,hd⟩
  · have h₁:y 1=0:=by
     apply(show Function.Injective R.subtype from Subtype.val_injective)
     rw[hy,(hx' h).1,mul_zero,map_zero]
    have h₂:y 2=0:=by
     apply(show Function.Injective R.subtype from Subtype.val_injective)
     rw[hy,(hx' h).2,mul_zero,map_zero]
    simp only[h,Polynomial.map_zero,mul_zero,zero_pow (by decide:2≠0),add_zero] at hz
    exact⟨C_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hu)),
     by rw[h₁,map_zero],by rw[h₂,map_zero]⟩
  exact independent hu hne hd hz
 intro i
 exact Fin.cases hzero.1 (Fin.cases hzero.2.1 (fun j=>by
  rw[Subsingleton.elim j 0]
  exact hzero.2.2)) i

theorem second(R:ValuationSubring Φ)(U:Polynomial R)(Q:Polynomial Φ)
  (hu:U.map (residue R)≠0):
  ∃(V:Polynomial R) (t l:Φ),Q=C t*V.map R.subtype+C l*U.map R.subtype ∧
   (V=0∨(V.map (residue R)≠0 ∧
    (U.map (residue R)).natDegree≠(V.map (residue R)).natDegree)) ∧
   V.natDegree≤ max U.natDegree Q.natDegree:=by
 let i:=(U.map (residue R)).natDegree
 have h₁:(U.map (residue R)).coeff i≠0:=by
  rw[show i=(U.map (residue R)).natDegree from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hu
 have h₂:(U.map R.subtype).coeff i≠0:=by
  rw[coeff_map]
  intro h
  have he:U.coeff i=0:=
   (show Function.Injective R.subtype from Subtype.val_injective) (h.trans (map_zero _).symm)
  exact h₁ (by rw[coeff_map,he,map_zero])
 let l:=Q.coeff i/(U.map R.subtype).coeff i
 let W:=Q-C l*U.map R.subtype
 have hw:W.coeff i=0:=by
  unfold W
  rw[coeff_sub,coeff_C_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h₂).symm
 by_cases hW:W=0
 · refine⟨0,0,l,?_,Or.inl rfl,by simp⟩
   simpa using (sub_eq_zero.mp hW)
 obtain⟨V,t,ht,hv,hv',hdeg⟩:=normalize R hW
 refine⟨V,t,l,sub_eq_iff_eq_add.mp hv,Or.inr ⟨hv',?_⟩,hdeg.trans ?_⟩
 · rw[hv,coeff_C_mul,coeff_map] at hw
   have hz:=(mul_eq_zero.mp hw).resolve_left ht
   have he:V.coeff i=0:=
    (show Function.Injective R.subtype from Subtype.val_injective) (hz.trans (map_zero _).symm)
   intro hi
   have h₃:(V.map (residue R)).coeff i=0:=by rw[coeff_map,he,map_zero]
   rw[show i=(V.map (residue R)).natDegree from hi,coeff_natDegree] at h₃
   exact leadingCoeff_ne_zero.mpr hv' h₃
 · exact(natDegree_sub_le ..).trans (max_le (le_max_right _ _)
    ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans (le_max_left _ _))))

private theorem reduce_left(R:ValuationSubring Φ)(ρ:R →+* κ)
  (P Q:Polynomial Φ)(hp:P≠0):
  ∃U V:Polynomial κ,U.natDegree≤ max P.natDegree Q.natDegree ∧
   V.natDegree≤ max P.natDegree Q.natDegree ∧
   ∀F:Polynomial R,Pencil P Q (F.map R.subtype)→ Pencil U V (F.map ρ):=by
 obtain⟨U,q,_,hP,hu,hd⟩:=normalize R hp
 obtain⟨V,t,l,hQ,hv,he⟩:=second R U Q hu
 refine⟨U.map ρ,V.map ρ,natDegree_map_le.trans (hd.trans (le_max_left _ _)),
  natDegree_map_le.trans (he.trans (max_le_max hd le_rfl)),?_⟩
 rintro F ⟨a,b,c,h⟩
 apply descend R ρ U V hu hv F
 refine⟨a*q^2+b*q*l+c*l^2,b*q*t+c*(t*l+l*t),c*t^2,?_⟩
 rw[h,hP,hQ]
 simp only[C_add,C_mul,C_pow]
 ring

end PencilDescent

theorem reduce_pencil(R:ValuationSubring Φ)(ρ:R →+* κ)(U V:Polynomial Φ):
  ∃U' V':Polynomial κ,U'.natDegree≤ max U.natDegree V.natDegree ∧
   V'.natDegree≤ max U.natDegree V.natDegree ∧
   ∀F:Polynomial R,Pencil U V (F.map R.subtype)→ Pencil U' V' (F.map ρ):=by
 by_cases hU:U=0
 · by_cases hV:V=0
   · subst U V
     refine⟨0,0,by simp,by simp,?_⟩
     rintro F ⟨a,b,c,h⟩
     have hf:F=0:=by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      simpa using h
     exact⟨0,0,0,by simp[hf]⟩
   obtain⟨P,Q,hP,hQ,h⟩:=PencilDescent.reduce_left R ρ V U hV
   rw[max_comm]
   refine⟨P,Q,hP,hQ,?_⟩
   rintro F ⟨a,b,c,hf⟩
   exact h F ⟨c,b,a,by rw[hf];ring⟩
 exact PencilDescent.reduce_left R ρ U V hU

end
section
open Polynomial IsLocalRing
variable{k:Type} [Field k]
set_option maxHeartbeats 1200000
theorem at_point_embedding{Φ:Type} [Field Φ](β:k)(ν:Polynomial k →+* Φ)
  (hi:Function.Injective ν):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R), ∀p:Polynomial k,
   ν p∈R∧ ∀q:R,(q:Φ)=ν p→ residue R q=ι (p.eval β):=by
 let e:Polynomial k ≃+* ν.range:=RingEquiv.ofBijective ν.rangeRestrict
  ⟨fun _ _ h=>hi (congrArg Subtype.val h),fun y=>by
   obtain⟨p,hp⟩:=y.property
   exact⟨p,Subtype.ext hp⟩⟩
 let g:ν.range →+* k:=(evalRingHom β).comp e.symm.toRingHom
 obtain⟨R,hR,hI⟩:=(RingHom.ker g).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
 have hin (p:Polynomial k):ν p∈R:=hR (ν.mem_range_self p)
 let j:Polynomial k →+* R:=ν.codRestrict R hin
 let ι:k →+* ResidueField R:=(residue R).comp (j.comp Polynomial.C)
 refine⟨R,ι,fun p=>⟨hin p,?_⟩⟩
 intro q hq
 have hq':q=j p:=Subtype.ext hq
 rw[hq']
 change residue R (j p)=residue R (j (C (p.eval β)))
 rw[←sub_eq_zero,←map_sub,←map_sub,residue_eq_zero_iff,←R.coe_mem_nonunits_iff]
 apply hI
 refine⟨e (p-C (p.eval β)),?_,rfl⟩
 change g (e (p-C (p.eval β)))=0
 change eval β (e.symm (e (p-C (p.eval β))))=0
 rw[e.symm_apply_apply,eval_sub,eval_C,sub_self]

theorem at_point(β:k)(E Φ:Type)[Field E][Field Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][Algebra E Φ]:
  let ν:=(algebraMap E Φ).comp (algebraMap (Polynomial k) E)
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R), ∀p:Polynomial k,
   ν p∈R∧ ∀q:R,(q:Φ)=ν p→ residue R q=ι (p.eval β):=
 at_point_embedding β _ ((algebraMap E Φ).injective.comp (IsFractionRing.injective _ E))

end
section
open Polynomial IsLocalRing Finset
variable{k Φ:Type} [Field k][Field Φ]
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}{U V:Polynomial Φ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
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

theorem specialize_pencil(β:k)(ν:Polynomial k →+* Φ)(hi:Function.Injective ν)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R)
   (U' V':Polynomial (ResidueField R)),
   U'.natDegree≤ max U.natDegree V.natDegree ∧
   V'.natDegree≤ max U.natDegree V.natDegree ∧
   ∀(P:ℕ→ Polynomial k) (m n:ℕ),(n.factorial:k)≠0 →
    Pencil U V (∑j∈range m,C (ν (P j))*Polynomial.X^j) →
    Pencil U' V' ((∑j∈range m,C ((taylor β (P j)).coeff n)*Polynomial.X^j).map ι):=by
 obtain⟨R,ι,hι⟩:=at_point_embedding β ν hi
 obtain⟨U',V',hu,hv,hs⟩:=reduce_pencil R (residue R) U V
 refine⟨R,ι,U',V',hu,hv,?_⟩
 intro P m n hn hp
 let a (j:ℕ):=(derivative^[n]) (P j)
 let r (j:ℕ):R:=⟨ν (a j),(hι (a j)).1⟩
 have h:Pencil U' V'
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
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option linter.all false
open Polynomial
variable{Φ:Type} [Field Φ]
variable{U V P Q Y:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}{x:Φ}
set_option maxHeartbeats 640000
set_option maxRecDepth 7000
theorem probe(hx:x∉F):∃L:Φ→Φ,L 1=0∧L x=1 ∧
  (∀a b,L (a+b)=L a+L b)∧(∀a b,b∈F→ L (a*b)=L a*b):=by
 let S:=Submodule.span F ({1}:Set Φ)
 have hxs:x∉S:=by
  intro h
  obtain⟨a,h⟩:=Submodule.mem_span_singleton.mp h
  rw[Algebra.smul_def,mul_one] at h
  exact hx (h ▸ a.property)
 obtain⟨f,hf,hs⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hxs inferInstance
 have h0:f 1=0:=by
  apply(Submodule.mem_bot (R:=F)).mp
  rw[←hs]
  exact⟨1,Submodule.subset_span (Set.mem_singleton 1),rfl⟩
 let L:Φ→Φ:=fun a=>algebraMap F Φ (f a/f x)
 have ha (a b:Φ):L (a+b)=L a+L b:=by
  simp[L,add_div]
 have hm (a b:Φ) (hb:b∈F):L (a*b)=L a*b:=by
  let t:F:=⟨b,hb⟩
  rw[mul_comm,show b*a=t•a from rfl]
  change algebraMap F Φ (f (t•a)/f x)=_*algebraMap F Φ t
  rw[map_smul,smul_eq_mul,mul_div_assoc,map_mul,mul_comm]
 have h1:L 1=0:=by simp[L,h0]
 have h2:L x=1:=by simp[L,hf]
 exact⟨L,h1,h2,ha,hm⟩

def pack(t:Φ)(R:ℕ→ Polynomial Φ)(n:ℕ):=
 ∑j∈Finset.range (n+1),C (t^j)*R j

theorem pack_coeff(t:Φ)(R:ℕ→ Polynomial Φ)(n i:ℕ):
  (pack t R n).coeff i= ∑j∈Finset.range (n+1),t^j*(R j).coeff i:=by
 simp only[pack,finsetSum_coeff,coeff_C_mul]

theorem Pencil.add(hp:Pencil U V P)(hq:Pencil U V Q):Pencil U V (P+Q):=by
 simpa using hp.sub (hq.scale (-1))

theorem Pencil.sum{ι:Type}{S:Finset ι}{R:ι→ Polynomial Φ}
  (h:∀j∈S,Pencil U V (R j)):Pencil U V (∑j∈S,R j):=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact⟨0,0,0,by simp⟩
 | @insert j s hj ih=>
  rw[Finset.sum_insert hj]
  exact(h _ (Finset.mem_insert_self ..)).add (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))


theorem Pencil.derivePack(hU:QuietRow F δ U)(hV:QuietRow F δ V)
  {t:Φ}(ht:t∈F)(hd:δ t∉F)
  {R:ℕ→ Polynomial Φ}{n:ℕ}
  (hR:∀j≤n+1, ∀i,(R j).coeff i∈F∧δ ((R j).coeff i)∈F)
  (h:Pencil U V (pack t R (n+1))):
  Pencil U V (pack t (fun j=>C ((j:Φ)+1)*R (j+1)) n):=by
 obtain⟨L,h1,h2,ha,hm⟩:=probe hd
 have hz (x:Φ) (hx:x∈F):L x=0:=by
  simpa[h1] using hm 1 x hx
 let l:Φ →+ Φ:=⟨⟨L,hz _ F.zero_mem⟩,ha⟩
 have step (j i:ℕ) (hj:j≤n):
   L (δ (t^(j+1)*(R (j+1)).coeff i)) =
    t^j*(((j:Φ)+1)*(R (j+1)).coeff i):=by
  obtain⟨hr,hδ⟩:=hR (j+1) (by omega) i
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul,ha,hz _ (mul_mem (pow_mem ht _) hδ),
   zero_add,δ.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,Nat.cast_succ]
  rw[show(R (j+1)).coeff i*(((j:Φ)+1)*(t^j*δ t)) =
   δ t*(t^j*(((j:Φ)+1)*(R (j+1)).coeff i)) by ring,hm,h2,one_mul]
  exact mul_mem (pow_mem ht _) (mul_mem (add_mem (natCast_mem F _) F.one_mem) hr)
 refine h.coeffwise hU hV (fun a=>L (δ a)) ?_ ?_ ?_
 · intro a b;rw[map_add,ha]
 · intro a b hb hdb
   rw[δ.leibniz,hdb,smul_zero,zero_add,smul_eq_mul,mul_comm b,hm _ _ hb]
 intro i
 rw[pack_coeff,pack_coeff]
 change _=l (δ _)
 rw[Finset.sum_range_succ' (fun j=>t^j*(R j).coeff i) (n+1),pow_zero,one_mul,
  map_add,map_add,map_sum,map_sum,show l (δ ((R 0).coeff i))=0 from hz _ (hR 0 (by omega) i).2,
  add_zero]
 refine Finset.sum_congr rfl ?_
 intro j hj
 rw[coeff_C_mul]
 exact(step j i (by simpa using Finset.mem_range.mp hj)).symm


theorem Pencil.unpack(hU:QuietRow F δ U)(hV:QuietRow F δ V)
  {t:Φ}(ht:t∈F)(hd:δ t∉F)
  {R:ℕ→ Polynomial Φ}{n:ℕ}
  (hn:∀j<n,(j:Φ)+1≠0)
  (hR:∀j≤n, ∀i,(R j).coeff i∈F∧δ ((R j).coeff i)∈F)
  (h:Pencil U V (pack t R n)):
  ∀j≤n,Pencil U V (R j):=by
 induction n generalizing R with
 | zero=>
  intro j hj
  have hj0:j=0:=by omega
  simpa[pack,hj0] using h
 | succ n ih=>
  have aux (j:ℕ) (hj:j≤n):Pencil U V (R (j+1)):=by
   have hp:=h.derivePack hU hV ht hd hR
   have h':=ih (R:=fun m=>C ((m:Φ)+1)*R (m+1)) (fun k hk=>hn k (by omega))
    (fun m hm i=>by
     rw[coeff_C_mul]
     have hc:=add_mem (natCast_mem F m) F.one_mem
     obtain⟨h₁,h₂⟩:=hR (m+1) (by omega) i
     rw[δ.leibniz,map_add,δ.map_natCast,δ.map_one_eq_zero,add_zero,smul_zero,add_zero,smul_eq_mul]
     exact⟨mul_mem hc h₁,mul_mem hc h₂⟩) hp j hj
   have hx:=h'.scale ((j:Φ)+1)⁻¹
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ (hn j (by omega)),map_one,one_mul] at hx
  rintro (_|j) hj
  · unfold pack at h
    rw[Finset.sum_range_succ',pow_zero,map_one,one_mul] at h
    have hu:=Pencil.sum (S:=Finset.range (n+1)) (fun i hi=>
     (aux i (by simpa using Finset.mem_range.mp hi)).scale (t^(i+1)))
    simpa using h.sub hu
  · exact aux j (by omega)

end
section
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
variable{a w l:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
theorem clean_marked{Mark:Form k→ Prop}
  (shrink:∀(α:k) p,Mark ((X 0-C α)*p)→Mark p)(Z:k→ Polynomial k→ Prop)(P Q:Form k)
  (hne:Q≠0)(hp:Boxed P a w l)(hq:Boxed Q a w l)
  (hl:Layered Q)(hM:Mark P)(hN:Mark Q)(hs:∀s Y,Z s Y→sample s Y Q*Y.derivative.derivative=sample s Y P):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤w ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)) ∧
   Layered Q∧Mark P∧Mark Q∧ ∀s Y,Z s Y→sample s Y Q*Y.derivative.derivative=sample s Y P:=by
 generalize hd:degreeOf 0 Q=d
 induction d using Nat.strong_induction_on generalizing P Q with
 | ind d ih=>
  by_cases hh:∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)
  · refine⟨P,Q,hne,?_,hh,hl,hM,hN,hs⟩
    intro R hR
    rcases hR with rfl|hR
    · exact hp
    · rw[show R=Q from hR]
      exact hq
  push Not at hh
  obtain⟨α,⟨P',rfl⟩,⟨Q',rfl⟩⟩:=hh
  have hs':=left_ne_zero_of_mul hne
  have hq':=right_ne_zero_of_mul hne
  have hdeg:degreeOf 0 Q'<d:=by
   have hj:=degreeOf_add_le 0 ((X 0-C α):Form k) (C α)
   rw[sub_add_cancel,degreeOf_X_self,degreeOf_C] at hj
   rw[degreeOf_mul_eq hs' hq'] at hd
   omega
  refine ih _ hdeg P' Q' hq' (hp.shrink hs') (hq.shrink hs') (hl.shrink hq') (shrink α _ hM) (shrink α _ hN) ?_ rfl
  intro s Y hY
  have hb:=hs s Y hY
  rw[map_mul,map_mul,mul_assoc] at hb
  refine mul_left_cancel₀ ?_ hb
  rw[map_sub,sample_X,sample_C]
  exact Polynomial.X_sub_C_ne_zero α



variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}

local notation "ξ" => algebraMap E Φ

def Marked(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(U V:Polynomial Φ)(P:Form k):Prop:=
 Pencil U V (back φ (MvPolynomial.map ν (restore P)))

theorem marked_shrink(α:k)(p:Form k)
  (h:Marked φ U V ((X 0-C α)*p)):Marked φ U V p:=by
 have hn:ξ (ν (Polynomial.X-Polynomial.C α))≠0:=
  (map_ne_zero_iff _ ((algebraMap E Φ).injective)).mpr ((map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
   (Polynomial.X_sub_C_ne_zero α))
 have ht:restore (X 0-C α)=C (Polynomial.X-Polynomial.C α):=by
  rw[←restore_time,map_sub insertTime,insert_X,insert_C]
 unfold Marked at h ⊢
 rw[map_mul,ht,map_mul,map_C,map_mul,back_C] at h
 have hh:=h.scale (ξ (ν (Polynomial.X-Polynomial.C α)))⁻¹
 rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hh

theorem marked_lower(A₀:A E){p:Aux k}{r:Polynomial k}
  (ha:A₀*C (ν r)=map ν p)(h:Pencil U V (back φ A₀)):
  Marked φ U V (lower p):=by
 unfold Marked
 rw[restore_lower,←ha,map_mul,back_C,mul_comm]
 exact h.scale _

theorem clear_marked[CharP E 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,ξ c∈F)
  (hy₀:φ (X 0)∈F)(hy₁:φ (X 1)∈F)(hy₂:φ (X 2)∉F)
  (G:B E)(hg:Irreducible G)(hz:Vertical G)
  (hd:level (some 2) G=1)
  (hy:level (some 0) G≤a)(hv:level (some 1) G≤30)
  (ht:G.natDegree≤l)(hp:Pencil U V (G.map (frontMap φ))):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)) ∧
   Layered Q∧Marked φ U V P∧Marked φ U V Q∧ ∀(s:k) (Y:Polynomial k),
    (G.map (eval ![ν Y,ν Y.derivative,ν Y.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y Q*Y.derivative.derivative=sample s Y P:=by
 obtain⟨hf,hsol⟩:=solve_heads G hd hy hv ht
 obtain⟨D,e,u,v,he,h₁,h₂,heq⟩:=hz
 let P:=headP G
 let Q:=headQ G
 have hq:Q≠0:=headQ_ne hd
 have h30:degreeOf 1 Q<2130706433:=lt_of_le_of_lt (hf Q (by simp[Q])).2.1 (by decide)
 obtain⟨m,R,B,hQ,hB,hR,hR'⟩:=
  vertical_split hq he h₂ h₁ (fun _=>vertical_factor D hq h30 (head_coprime hg hd) heq)
 obtain⟨S,T,r,hr,hS,hT,hl⟩:=clear_layers (k:=k) P Q R B m hQ hB hR hR'
 have hs:Pencil U V (-back φ P+Polynomial.C (φ (X 2))*back φ Q):=by
  rw[read_head hd] at hp
  rw[neg_add_eq_sub,mul_comm]
  exact hp
 have hh:∀i,(-back φ P).coeff i∈F:=fun i=>by
  rw[Polynomial.coeff_neg]
  exact F.neg_mem (back_coeff hc hy₀ hy₁ P i)
 obtain⟨hP,hQ'⟩:=Pencil.separate hU hV hy₂ hh (back_coeff hc hy₀ hy₁ Q) hs
 have hP':Pencil U V (back φ P):=by simpa using hP.scale (-1)
 refine clean_marked (marked_shrink (φ:=φ) (U:=U) (V:=V)) _
  (lower S) (lower T) (neq_clear hr hT hq) ?_ ?_ hl
  (marked_lower _ hS hP') (marked_lower _ hT hQ') ?_

 · obtain⟨j₀,j₁,j₂⟩:=hf P (by simp[P])
   exact⟨(degree_clear hS 0).trans j₀,(degree_clear hS 1).trans j₁,
    (degree_clear hS 2).trans j₂⟩
 · obtain⟨j₀,j₁,j₂⟩:=hf Q (by simp[Q])
   exact⟨(degree_clear hT 0).trans j₀,(degree_clear hT 1).trans j₁,
    (degree_clear hT 2).trans j₂⟩
 · intro s Y he
   apply IsFractionRing.injective (Polynomial k) E
   rw[map_mul,sample_clear hT,sample_clear hS,mul_right_comm,hsol _ _ _ _ he]

end
section
set_option linter.all false
open Polynomial Finset
variable{Φ k:Type} [Field Φ][Field k]
variable{U V:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}
set_option maxHeartbeats 780000
set_option maxRecDepth 7000
def stable(F:Subfield Φ)(δ:Derivation ℤ Φ Φ):Subfield Φ where
 carrier:={x | x∈F∧δ x∈F}
 zero_mem':=⟨F.zero_mem,by rw[map_zero];exact F.zero_mem⟩
 one_mem':=⟨F.one_mem,by rw[δ.map_one_eq_zero];exact F.zero_mem⟩
 add_mem':=fun {x y} hx hy=>
  ⟨add_mem hx.1 hy.1,by rw[map_add];exact add_mem hx.2 hy.2⟩
 neg_mem':=fun {x} hx=>
  ⟨neg_mem hx.1,by rw[map_neg];exact neg_mem hx.2⟩
 mul_mem':=fun {x y} hx hy=>⟨mul_mem hx.1 hy.1,by
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
 inv_mem':=fun {x} hx=>⟨inv_mem hx.1,by
  rw[δ.leibniz_inv,smul_eq_mul]
  exact mul_mem (neg_mem (pow_mem (inv_mem hx.1) _)) hx.2⟩

theorem quiet_stable(hU:QuietRow F δ U):QuietRow (stable F δ) δ U:=by
 intro i
 exact⟨⟨(hU i).1,by rw[(hU i).2];exact F.zero_mem⟩,(hU i).2⟩


def stripe(ν:Polynomial k →+* Φ)(R:ℕ→ Polynomial k):Polynomial Φ:=
 ∑j∈range 360,C (ν (R j))*Polynomial.X^j

theorem stripe_mem(ν:Polynomial k →+* Φ)(R:ℕ→ Polynomial k)
  (hc:∀p,ν p∈F)(i:ℕ):(stripe ν R).coeff i∈F:=by
 rw[stripe,finsetSum_coeff]
 refine F.sum_mem fun j _=> ?_
 rw[coeff_C_mul,coeff_X_pow]
 apply mul_mem (hc _)
 split
 · exact F.one_mem
 exact F.zero_mem

theorem Pencil.levels[CharP Φ 2130706433]
  (ν:Polynomial k →+* Φ)(R:ℕ→ℕ→ℕ→ Polynomial k)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative)(hc:∀p,ν p∈F)
  {y v:Φ}(hy:y∈F)(hv:v∈F)(hy':δ y=v)(hv':δ v∉F)
  (hp:Pencil U V (pack v (fun b=>pack y (fun a=>stripe ν (R a b)) 85) 30)):
  ∀a<86, ∀b<31,Pencil U V (stripe ν (R a b)):=by
 have hn (m:ℕ) (hm:m≤85):(m:Φ)+1≠0:=by
  rw[←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff Φ 2130706433]
  exact fun h=>(show m+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hy₀:y∈stable F δ:=⟨hy,by rw[hy'];exact hv⟩
 have hv₀:δ y∉stable F δ:=by
  rw[hy']
  exact fun h=>hv' h.2
 have h₀ (p:Polynomial k):ν p∈stable F δ:=⟨hc p,by rw[hd];exact hc _⟩
 have h₁ (p:Polynomial k):ν p∈stable (stable F δ) δ:=
  ⟨h₀ p,by rw[hd];exact h₀ _⟩
 have hb (b i:ℕ):
   (pack y (fun a=>stripe ν (R a b)) 85).coeff i∈stable F δ:=by
  rw[pack_coeff]
  exact(stable F δ).sum_mem fun j _=>
   mul_mem (pow_mem hy₀ _) (stripe_mem ν _ h₀ i)
 intro a ha b hbl
 have hA:=hp.unpack hU hV hv hv' (fun j hj=>hn j (by omega))
  (fun b _ i=>hb b i) b (by omega)
 exact hA.unpack (quiet_stable hU) (quiet_stable hV) hy₀ hv₀
  (fun j hj=>hn j (by omega)) (fun a _ i=>stripe_mem ν _ h₁ i) a (by omega)

end
end
section
set_option linter.all false
open MvPolynomial Finset Aster71.Plane.QuadTaylor
variable{k:Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
private theorem swap_sums{ι M:Type} [AddCommMonoid M](s:Finset ι)
  (u:ℕ→ℕ→ℕ→ι→M):
  (∑t∈s, ∑a∈range 86, ∑b∈range 31, ∑j∈range 360,u a b j t) =
  ∑a∈range 86, ∑b∈range 31, ∑j∈range 360, ∑t∈s,u a b j t:=by
 rw[sum_comm]
 refine sum_congr rfl fun a _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun b _=> ?_
 rw[sum_comm]

private def grid(P:Form k)(a b j:ℕ):Polynomial k:=
 ∑t∈P.support,if t 1=a∧t 2=b∧t 3=j then
  Polynomial.C (P.coeff t)*Polynomial.X^t 0 else 0

private theorem grid_sum(P:Form k)
  (hP:degreeOf 1 P≤85∧degreeOf 2 P≤30∧degreeOf 3 P≤359):
  P= ∑a∈range 86, ∑b∈range 31, ∑j∈range 360,
   insertTime (grid P a b j)*(MvPolynomial.X 1)^a *
   (MvPolynomial.X 2)^b*(MvPolynomial.X 3)^j:=by
 classical
 simp only[grid,map_sum,sum_mul]
 rw[←swap_sums]
 conv_lhs=>rw[P.as_sum]
 refine sum_congr rfl fun t ht=> ?_
 have h₁:=(monomial_le_degreeOf 1 ht).trans hP.1
 have h₂:=(monomial_le_degreeOf 2 ht).trans hP.2.1
 have h₃:=(monomial_le_degreeOf 3 ht).trans hP.2.2
 rw[sum_eq_single_of_mem (t 1) (mem_range.mpr (show t 1<86 by omega))]
 · rw[sum_eq_single_of_mem (t 2) (mem_range.mpr (show t 2<31 by omega))]
   · rw[sum_eq_single_of_mem (t 3) (mem_range.mpr (show t 3<360 by omega))]
     · rw[if_pos ⟨rfl,rfl,rfl⟩,map_mul,map_pow,insert_C,insert_X,
        monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp)]
       simp[Fin.prod_univ_four,mul_assoc]
     · intro j _ h
       simp[Ne.symm h]
   · intro b _ h
     simp[Ne.symm h]
 · intro a _ h
   simp[Ne.symm h]

private theorem restore_var(i:Fin 3):
  restore (MvPolynomial.X i.succ:Form k)=(MvPolynomial.X i:Aux k):=by
 rw[restore,eval₂Hom_X',Fin.cons_succ]

theorem form_grid(P:Form k)
  (hP:degreeOf 1 P≤85∧degreeOf 2 P≤30∧degreeOf 3 P≤359):
  ∃R:ℕ→ℕ→ℕ→ Polynomial k,
   (∀z Y,sample z Y P= ∑a∈range 86, ∑b∈range 31, ∑j∈range 360,
    R a b j*Y^a*Y.derivative^b*(Polynomial.C z)^j) ∧
   ∀(D:Type) [CommRing D] (ν:Polynomial k →+* D) (x y v:D),
    eval₂Hom ν ![y,v,x] (restore P) =
     ∑b∈range 31,v^b*(∑a∈range 86,y^a * ∑j∈range 360,ν (R a b j)*x^j):=by
 refine⟨grid P,?_,?_⟩
 · intro z Y
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,sample_time,sample_X]
   rfl
 · intro D _ ν x y v
   have h1:restore (MvPolynomial.X 1:Form k)=(MvPolynomial.X 0:Aux k):=
    restore_var 0
   have h2:restore (MvPolynomial.X 2:Form k)=(MvPolynomial.X 1:Aux k):=
    restore_var 1
   have h3:restore (MvPolynomial.X 3:Form k)=(MvPolynomial.X 2:Aux k):=
    restore_var 2
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,restore_time,h1,h2,h3,eval₂Hom_C,eval₂Hom_X',mul_sum]
   rw[sum_comm]
   refine sum_congr rfl fun b _=>sum_congr rfl fun a _=>sum_congr rfl fun j _=> ?_
   change ν (grid P a b j)*y^a*v^b*x^j=v^b*(y^a*(ν (grid P a b j)*x^j))
   ring

end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}
local notation "ξ" => algebraMap E Φ
open IsLocalRing
local notation "pc" => Polynomial.C
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
theorem clockGrid(p:Aux k):
  back φ (MvPolynomial.map ν p) =
   eval₂Hom (Polynomial.C.comp κ) ![pc (φ (X 0)),pc (φ (X 1)),Polynomial.X] p:=by
 induction p using MvPolynomial.induction_on with
 | C t=>
  rw[map_C,back_C,eval₂Hom_C]
  rfl
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_X,map_mul,hp,back_X,map_mul,eval₂Hom_X']

theorem marked_rows[CharP k 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hy':δ (φ (X 0))=φ (X 1))(hv':δ (φ (X 1))∉F)
  (β:k):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R)
   (U' V':Polynomial (ResidueField R)),
   U'.natDegree≤ max U.natDegree V.natDegree ∧
   V'.natDegree≤ max U.natDegree V.natDegree ∧
   ∀P:Form k,Boxed P 85 30 359→Marked φ U V P→ PencilRows ι β U' V' P:=by
 have hi:Function.Injective κ:=
  (algebraMap E Φ).injective.comp (IsFractionRing.injective ..)
 obtain⟨R,ι,U',V',hu,hv₁,hs⟩:=specialize_pencil β κ hi hU hV hd
 refine⟨R,ι,U',V',hu,hv₁,?_⟩
 intro P hP hp
 obtain⟨L,hL,hJ⟩:=form_grid P hP
 refine⟨L,hL,?_⟩
 intro a ha b hb n hn
 refine hs (L a b) 360 n ?_ ?_
 · clear * - hn
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun h=>(show n+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hcap (p:Polynomial k):κ p∈F:=hc _
 have haux:Pencil U V (pack (φ (X 1)) (fun b=>
   pack (φ (X 0)) (fun a=>stripe κ (L a b)) 85) 30):=by
  have hx:=hJ (Polynomial Φ) (Polynomial.C.comp κ) Polynomial.X (pc (φ (X 0))) (pc (φ (X 1)))
  unfold Marked at hp
  rw[clockGrid,hx] at hp
  simpa only[pack,stripe,←map_pow,RingHom.comp_apply] using hp
 exact Pencil.levels κ L hU hV hd hcap hy hv hy' hv' haux a ha b hb

end
end Aster71.Plane.Quad
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}
local notation "ξ" => algebraMap E Φ
open IsLocalRing
local notation "pc" => Polynomial.C
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)
def Compressed(P Q:Form k):Prop:=
 ∀β:k, ∃(L:Type) (_:Field L) (ι:k →+* L) (A B:Polynomial L),
  A≠0∧A.natDegree≤359∧B.natDegree≤359 ∧
   PencilRows ι β A B P∧PencilRows ι β A B Q

theorem shift_empty{K:Type} [Field K]{ι:k →+* K}{β:k}{P:Form k}
  {V:Polynomial K}(h:PencilRows ι β 0 V P):PencilRows ι β 1 V P:=by
 obtain⟨R,he,h⟩:=h
 refine⟨R,he,fun a ha b hb n hn=> ?_⟩
 obtain⟨c,d,e,h⟩:=h a ha b hb n hn
 exact⟨0,0,e,by simpa using h⟩

theorem compressed_pair[CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hy':δ (φ (X 0))=φ (X 1))(hv':δ (φ (X 1))=φ (X 2))(hw:φ (X 2)∉F)
  (G:B E)(hg:Irreducible G)(hz:Vertical G)
  (hx:level (some 2) G=1)(ha:level (some 0) G≤85)
  (hr:level (some 1) G≤30)(ht:G.natDegree≤359)
  (hU':U.natDegree≤G.natDegree)(hV':V.natDegree≤G.natDegree)
  (hp:Pencil U V (G.map (frontMap φ))):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)) ∧
   Layered Q∧Compressed P Q∧ ∀(s:k) (Y:Polynomial k),
    (G.map (eval ![ν Y,ν Y.derivative,ν Y.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y Q*Y.derivative.derivative=sample s Y P:=by
 obtain⟨P,Q,hQ,hb,hi,hq,h₁,h₂,hs⟩:=
  clear_marked (k:=k) hU hV hc hy hv hw G hg hz hx ha hr ht hp
 refine⟨P,Q,hQ,hb,hi,hq,fun β=> ?_,hs⟩
 obtain⟨R,ι,A,B,hA,hB,hrows⟩:=
  marked_rows hU hV hd hc hy hv hy' (by rw[hv'];exact hw) β
 have h₀:=(max_le hU' hV').trans ht
 have hP₀:=hrows P (hb P (by simp)) h₁
 have hQ₀:=hrows Q (hb Q (by simp)) h₂
 by_cases h:A=0
 · subst A
   exact⟨_,inferInstance,ι,1,B,one_ne_zero,by simp,hB.trans h₀,shift_empty hP₀,shift_empty hQ₀⟩
 exact⟨_,inferInstance,ι,A,B,h,hA.trans h₀,hB.trans h₀,hP₀,hQ₀⟩

end Aster71.Plane.Quad
end
