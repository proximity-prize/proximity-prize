-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart113
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Pack_K1_13_6_1_4Geometry
set_option autoImplicit true
section
namespace lEO
noncomputable section
open Polynomial K1 dZV
open scoped BigOperators
abbrev kbC:=FractionRing (Polynomial lEy)
abbrev lEJ:=AlgebraicClosure kbC
end
end lEO
end
end Merged_Pack_K1_13_6_1_4Geometry
section Merged_Fast023
set_option autoImplicit true
namespace a6C
noncomputable section
open K1 Polynomial
section
open scoped BigOperators
abbrev L:=AlgebraicClosure K
abbrev FX:=FractionRing (Polynomial L)
abbrev Seeds:=MvPolynomial (Fin 2) FX
abbrev Equation:=Polynomial Seeds
def a7X(g:(Polynomial K)):(Polynomial L):=g.map (algebraMap K L)
def atX(g:(Polynomial K)):FX:=algebraMap (Polynomial L) FX (a7X g)
def dLt:K →+* FX:=
 (algebraMap (Polynomial L) FX).comp ((Polynomial.C:L →+* (Polynomial L)).comp (algebraMap K L))
def lFz(z:K):Seeds →+* FX:=
 MvPolynomial.eval ![dLt z,(dLt z)^p]
def lFe(f:Equation)(z:K)(S:(Polynomial K)):FX:=
 f.eval₂ (lFz z) (atX S)
abbrev Jet:=Polynomial Equation
structure Shape where
 m:ℕ
 B:ℕ
 J:ℕ
 U:ℕ
 deriving DecidableEq
def lE8(f:Equation)(b:ℕ):Prop:=
 ∀i,(f.coeff i).totalDegree≤b
def triangle(U:ℕ):ℕ:=(U+1)*(U+2)/2
def slots(U bg4:ℕ):ℕ:=
 if bg4≤U then triangle (U-bg4) else 0
abbrev lEB:=Shape→ℕ→ Submodule FX Jet
def lGd(s:Shape)(g:ℕ→ℕ→ℕ):ℕ:=
 ∑q∈Finset.range (s.B+1), ∑j∈Finset.range (min q s.J+1),g q j
def gbv(P:Jet)(z:K)(S:(Polynomial K)):FX:=
 P.eval₂ (eval₂RingHom (lFz z) (atX S)) (atX S.derivative)
def lGj(i:Fin 2):Seeds →+* Polynomial Seeds:=
 MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
  (fun j=>C (MvPolynomial.X j:Seeds)+if j=i then Polynomial.X (R:=Seeds) else 0)
def lF7(i:Fin 2)(r:ℕ)(P:Jet):Jet:=
 P.sum fun j g=>monomial j (g.sum fun k c=>monomial k ((lGj i c).coeff r))
end
section
theorem trim(P:(Polynomial L))(h:ℕ)(hh:h≤P.natDegree):
  ∃H:(Polynomial L),H.Monic∧H.natDegree=h∧H∣P:=by
 classical
 have hc:0<(P.roots.powersetCard h).card:=by
  rw[Multiset.card_powersetCard,IsAlgClosed.card_roots_eq_natDegree]
  exact Nat.choose_pos hh
 obtain⟨s,hs⟩:=Multiset.card_pos_iff_exists_mem.mp hc
 obtain⟨hle,hsize⟩:=Multiset.mem_powersetCard.mp hs
 exact⟨_,monic_multisetProd_X_sub_C s,(natDegree_multiset_prod_X_sub_C_eq_card s).trans hsize,
  (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans P.prod_multiset_X_sub_C_dvd⟩
theorem lGk(P:(Polynomial K)):
  a7X (P.map twist)=(a7X P).map (frobenius L p):=by
 simp only[a7X,Polynomial.map_map,twist,RingHom.frobenius_comm]
end
end
end a6C
end Merged_Fast023
section Merged_Fast029
set_option autoImplicit true
section
namespace dHs
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators
def lFd(G:Jet):Prop:=
 ∃j i,0<((G.coeff j).coeff i).totalDegree
abbrev ODE:=Polynomial (Polynomial FX)
def lFu(G:ODE)(S:(Polynomial K)):FX:=
 G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
abbrev dJB:=MvPolynomial (Fin 4) FX
abbrev dHH:=MvPolynomial (Fin 3) FX
def dLl:Seeds →+* dHH:=
 (MvPolynomial.rename (Fin.castLE (by decide:2≤3))).toRingHom
def dLk:dHH →+* dJB:=
 (MvPolynomial.rename (Fin.castLE (by decide:3≤4))).toRingHom
def toRoot:Equation →+* dHH:=eval₂RingHom dLl (MvPolynomial.X 2)
def toJet:Jet →+* dJB:=eval₂RingHom (dLk.comp toRoot) (MvPolynomial.X 3)
def lFZ(z:K)(S:(Polynomial K)):dHH →+* FX:=
 MvPolynomial.eval ![dLt z,(dLt z)^p,atX S]
def lFC(z:K)(S:(Polynomial K)):dJB →+* FX:=
 MvPolynomial.eval ![dLt z,(dLt z)^p,atX S,atX S.derivative]
private theorem lFn(a b y:FX)(f:Equation):
  MvPolynomial.eval ![a,b,y] (toRoot f)=f.eval₂ (MvPolynomial.eval ![a,b]) y:=by
 have hseed:(MvPolynomial.eval ![a,b,y]).comp dLl=MvPolynomial.eval ![a,b]:=by
  apply RingHom.ext
  intro g
  change MvPolynomial.eval ![a,b,y] (MvPolynomial.rename (Fin.castLE (by decide:2≤3)) g)=_
  rw[MvPolynomial.eval_rename]
  have hvec: ![a,b,y] ∘ Fin.castLE (by decide:2≤3)= ![a,b]:=by
   funext i
   fin_cases i<;>rfl
  rw[hvec]
 change MvPolynomial.eval ![a,b,y] (f.eval₂ dLl (MvPolynomial.X 2))=_
 rw[Polynomial.hom_eval₂,hseed,MvPolynomial.eval_X]
 rfl
private theorem lFm(a b y v:FX)(f:dHH):
  MvPolynomial.eval ![a,b,y,v] (dLk f)=MvPolynomial.eval ![a,b,y] f:=by
 change MvPolynomial.eval ![a,b,y,v] (MvPolynomial.rename (Fin.castLE (by decide:3≤4)) f)=_
 rw[MvPolynomial.eval_rename]
 have hvec: ![a,b,y,v] ∘ Fin.castLE (by decide:3≤4)= ![a,b,y]:=by
  funext i
  fin_cases i<;>rfl
 rw[hvec]
theorem lFo(z:K)(S:(Polynomial K))(f:Equation):
  lFC z S (dLk (toRoot f))=lFe f z S:=
 (lFm (dLt z) _ _ _ (toRoot f)).trans (lFn (dLt z) _ _ f)
theorem lFp(z:K)(S:(Polynomial K))(P:Jet):
  lFC z S (toJet P)=gbv P z S:=by
 have h:(lFC z S).comp (dLk.comp toRoot) =
   eval₂RingHom (lFz z) (atX S):=by
  exact RingHom.ext (lFo z S)
 have hv:lFC z S (MvPolynomial.X 3)=atX S.derivative:=by
  simp[lFC]
 change lFC z S (P.eval₂ (dLk.comp toRoot) (MvPolynomial.X 3))=_
 rw[Polynomial.hom_eval₂,h,hv]
 rfl
def lEV(I:Ideal dJB)(z:K)(S:(Polynomial K)):Prop:=
 I≤RingHom.ker (lFC z S)
def lEW(I:Ideal dHH)(z:K)(S:(Polynomial K)):Prop:=
 I≤RingHom.ker (lFZ z S)
abbrev SeedField:=FractionRing Seeds
def dIt(i:Fin 2):SeedField:=
 algebraMap Seeds SeedField (MvPolynomial.X i)
def lF8{n:ℕ}(i j:Fin n):MvPolynomial (Fin n) SeedField:=
 MvPolynomial.X i+MvPolynomial.C (dIt 0)*MvPolynomial.X j -
  MvPolynomial.C (dIt 1)
def dJA{n:ℕ}(i:Fin n):MvPolynomial (Fin n) SeedField:=
 MvPolynomial.X i-MvPolynomial.C (dIt 1)
abbrev CoordinateRing{R:Type} [CommRing R] (I:Ideal R):=R ⧸ I
abbrev dJM(I:Ideal dJB):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {lF8 0 1})
abbrev dJN(I:Ideal dJB):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {dJA 2})
abbrev lE4(I:Ideal dHH):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {lF8 0 1})
abbrev dHJ(I:Ideal dHH):=
 CoordinateRing (I.map (MvPolynomial.map (algebraMap FX SeedField))⊔Ideal.span {dJA 2})
def lFc(I:Ideal dHH)(g H:ℕ):Prop:=
 I.IsPrime ∧
  ∃C₀:MvPolynomial (Fin 2) L,Irreducible C₀ ∧
   I.comap dLl =
    Ideal.span {(MvPolynomial.map
     ((algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))) C₀)} ∧
   Module.Finite SeedField (lE4 I) ∧
   Module.finrank SeedField (lE4 I)=C₀.totalDegree*g ∧
   Module.Finite SeedField (dHJ I) ∧
   Module.finrank SeedField (dHJ I)≤H
abbrev lEH:=MvPolynomial (Fin 2) SeedField
def lFP:dJB →+* lEH:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
  ![MvPolynomial.C (dIt 0),MvPolynomial.C (dIt 1),MvPolynomial.X 0,MvPolynomial.X 1]
abbrev lE1(I:Ideal dJB):=
 CoordinateRing (I.map lFP)
def lFO:dJB →+* lEH:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
  ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.C (dIt 0),MvPolynomial.C (dIt 1)]
abbrev lEY(I:Ideal dJB):=
 CoordinateRing (I.map lFO)
end
end dHs
end
section
set_option maxSynthPendingDepth 8
namespace lEP
noncomputable section
open a6C dHs Polynomial UniqueFactorizationMonoid
private def bpj(V:Submodule FX Jet)(G:Jet):Submodule FX V where
 carrier:={Q | G∣(Q:Jet)}
 zero_mem':=dvd_zero G
 add_mem':=fun hP hQ=>dvd_add hP hQ
 smul_mem' a:=by
  rintro Q ⟨R,hR⟩
  exact⟨a•R,by
   change a•(Q:Jet)=G*(a•R)
   rw[hR,mul_smul_comm]⟩
theorem lFq(P:Jet)(hP:P≠0)(V:Submodule FX Jet)
  (hn:∃Q∈V,Q≠0)
  (hproper:∀G:Jet,Irreducible G→G∣P→0<G.natDegree→lFd G →
   ∃Q∈V, ¬ G∣Q):
  ∃Q∈V,Q≠0 ∧
   ∀G:Jet,Irreducible G→G∣P→0<G.natDegree→lFd G→ ¬ G∣Q:=by
 classical
 let:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 let I:={H:Jet // H∈factors P}
 let:Finite I:=Set.finite_coe_iff.mpr (factors P).finite_toSet
 let lAZ:Option I→ Submodule FX V:=fun k=>
  match k with
  | none=> ⊥
  | some H=>
   if ∃G:Jet,Irreducible G∧G∣P∧0<G.natDegree∧lFd G ∧
     Associated G H.val then bpj V H.val else ⊥
 have bot_proper:(⊥ : Submodule FX V)≠ ⊤ := by
  obtain⟨Q,hQ,hnQ⟩:=hn
  intro heq
  have hmem:(⟨Q,hQ⟩:V)∈(⊥ : Submodule FX V):=heq ▸ Submodule.mem_top
  exact hnQ (congrArg Subtype.val ((Submodule.mem_bot FX).mp hmem))
 have ht:∀k,lAZ k≠ ⊤ := by
  intro k
  cases k with
  | none=>exact bot_proper
  | some H=>
   change (if _ then bpj V H.val else ⊥)≠ ⊤
   split_ifs with h
   · obtain⟨G,hi,hd,hv,hs,ha⟩:=h
     obtain⟨Q,hQ,hnQ⟩:=hproper G hi hd hv hs
     intro heq
     have hmem:(⟨Q,hQ⟩:V)∈bpj V H.val:=heq ▸ Submodule.mem_top
     exact hnQ (ha.dvd.trans (show H.val∣Q from hmem))
   · exact bot_proper
 obtain⟨Q,hQ⟩:=
  Submodule.exists_forall_notMem_of_forall_ne_top (K:=FX) (M:=V) lAZ ht
 refine⟨Q.val,Q.property, ?_, ?_⟩
 · intro hz
   exact hQ none ((Submodule.mem_bot FX).mpr (Subtype.ext hz))
 · intro G hi hd hv hs hdiv
   obtain⟨H,hH,ha⟩:=exists_mem_factors_of_dvd hP hi hd
   let k:I:=⟨H,hH⟩
   apply hQ (some k)
   change Q∈(if _ then bpj V H else ⊥)
   rw[ite_eq_left ⟨G,hi,hd,hv,hs,ha⟩]
   exact ha.symm.dvd.trans hdiv
end
end lEP
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace lER
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators
abbrev lEN:=Polynomial (Polynomial FX)
abbrev hEX:=PrimeSpectrum Jet
def lFv:lEN →+* Jet:=
 Polynomial.mapRingHom (Polynomial.mapRingHom MvPolynomial.C)
def lFu(G:lEN)(S:(Polynomial K)):FX:=
 G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
def lE5(G:Jet)(s:Shape):Prop:=
 ∀v y,(G.coeff v).coeff y≠0 →
  y+v≤ s.B∧v≤ s.J∧((G.coeff v).coeff y).totalDegree≤ s.U
def lFb(h:ℕ)(rows:lEB)(s:Shape):Prop:=
 ∀W, ∀P∈rows s W, ∀i r,lF7 i r P∈rows s (W+2*h*r)
def lET(P Q:Jet):Prop:=
 ∀D:Jet,Irreducible D→D∣P→D∣Q→0<D.natDegree →
  D∈Set.range lFv
abbrev SeedField:=FractionRing Seeds
abbrev lE9:=AlgebraicClosure SeedField
abbrev JetField:=FractionRing lEN
abbrev lEL:=AlgebraicClosure JetField
abbrev lEG:=Polynomial (Polynomial lE9)
def lF6:Seeds →+* lE9:=
 (algebraMap SeedField lE9).comp (algebraMap Seeds SeedField)
def lFB:lEN →+* lEL:=
 let first:lEN →+* JetField:=algebraMap lEN JetField
 let second:JetField →+* lEL:=algebraMap JetField lEL
 second.comp first
def lF5(y v:lE9):Jet →+* lE9:=
 eval₂RingHom (eval₂RingHom lF6 y) v
def lEX(q:hEX)(y v:lE9):Prop:=
 RingHom.ker (lF5 y v)=q.asIdeal
structure Parent(q:hEX):Prop where
 lFA:q.asIdeal.height=2
 lGb:∃y v,lEX q y v∧IsSeparable SeedField y∧IsSeparable SeedField v
 lFG:∃g:Jet →+* lEL,
  g.comp lFv=lFB∧RingHom.ker g=q.asIdeal ∧
   ∀i:Fin 2,IsSeparable JetField (g (C (C (MvPolynomial.X i))))
def lFs(P:Jet):lEG:=P.map (Polynomial.mapRingHom lF6)
def lFr(y v:lE9):Ideal lEG:=
 Ideal.span {C (R:=Polynomial lE9) (Polynomial.X (R:=lE9)-C y),
  Polynomial.X (R:=Polynomial lE9)-C (C v)}
def dZZ(q:hEX)(P:Jet)(m:ℕ):Prop:=
 ∀y v,lEX q y v→lFs P∈lFr y v^m
abbrev lED:=MvPolynomial (Fin 2) (Polynomial L)
abbrev lEC:=Polynomial lED
def lFN:lEC →+* Equation:=
 Polynomial.mapRingHom (MvPolynomial.map (algebraMap (Polynomial L) FX))
def lFf(g:lEC):lEC:=
 g.sum fun j a=>monomial j (∑e∈MvPolynomial.support a,MvPolynomial.monomial e (AddMonoidAlgebra.coeff a e).derivative)
def lEK(f:Equation)(g:lEC)(a:(Polynomial L)):Prop:=
 a≠0∧lFN g=C (MvPolynomial.C (algebraMap (Polynomial L) FX a))*f
inductive Slice where
 | seed | ordinate | mixed | jets
structure lFa where
 curve:Seeds
 lFi:curve≠0
 points:Finset (FX×FX)
def lFa.Covers(C:lFa)(z:K):Prop:=
 lFz z C.curve=0∨(dLt z,dLt z^p)∈C.points
structure lE2(qs:Finset hEX) (f:Equation):Prop where
 positive:0<f.natDegree
 primitive:f.IsPrimitive
 separable:(f.map (algebraMap Seeds SeedField)).Separable
 afN:∀q∈qs,C f∈q.asIdeal
 lFj:∀(P:Jet) (k:ℕ),P≠0 →
  (∀q∈qs,dZZ q P k)→f^(k-P.natDegree)∣P.leadingCoeff
end
end lER
end
section
set_option maxSynthPendingDepth 8
section
namespace lEQ
noncomputable section
open K1 a6C dHs Polynomial
open scoped Classical
def lE5(P:Jet)(s:Shape):Prop:=
 ∀j i,(P.coeff j).coeff i≠0 →
  i+j≤ s.B∧j≤ s.J∧((P.coeff j).coeff i).totalDegree≤ s.U
def lEU(G:ODE)(B J:ℕ):Prop:=
 G≠0∧G.natDegree≤J∧ ∀j i,(G.coeff j).coeff i≠0→i+j≤B
def lFw:ODE →+* Jet:=lER.lFv
structure lEI(P:Jet) (s:Shape) where
 equation:ODE
 lFl:lEU equation s.B s.J
 residual:Jet
 factorization:P=lFw equation*residual
 lGf:∀G:ODE,Irreducible (lFw G)→ ¬ lFw G∣residual
def lFx(G:ODE)(I:Ideal dJB):Prop:=
 toJet (lFw G)∈I
abbrev lE7:=FractionRing (MvPolynomial (Fin 4) FX)
abbrev lE6:=MvPolynomial (Fin 4) lE7
def lGe(i:Fin 4):lE7:=
 algebraMap (MvPolynomial (Fin 4) FX) lE7 (MvPolynomial.X i)
def lF1:dJB →+* lE6:=MvPolynomial.map (algebraMap FX lE7)
def lF4:lE6:=
 MvPolynomial.X 0+MvPolynomial.C (lGe 0)*MvPolynomial.X 1 -
  MvPolynomial.C (lGe 2)
def lF3:lE6:=
 MvPolynomial.X 2+MvPolynomial.C (lGe 1)*MvPolynomial.X 3 -
  MvPolynomial.C (lGe 3)
abbrev lE0(I:Ideal dJB):=
 CoordinateRing (I.map lF1⊔Ideal.span {lF4,(MvPolynomial.X 2 -
  MvPolynomial.C (lGe 3))})
abbrev lEZ(I:Ideal dJB):=
 CoordinateRing (I.map lF1⊔Ideal.span {lF4,lF3})
def lFW:Polynomial FX →+* dJB:=
 eval₂RingHom MvPolynomial.C (MvPolynomial.X 2)
def lFD:ODE →+* dJB:=toJet.comp lFw
structure Active(I:Ideal dJB):Prop where
 prime:I.IsPrime
 dimension:ringKrullDim (CoordinateRing I)=2
 lGa:Module.Finite SeedField (lE1 I)
 lFY:Module.Finite lE7 (lE0 I)
 lFR:Module.Finite lE7 (lEZ I)
 lFE:Module.Finite SeedField (lEY I)
 lGc:0<Module.finrank SeedField (lE1 I) ∧
  Module.finrank SeedField (lE1 I)<p
 lFS:Module.finrank lE7 (lEZ I)<p
 lFF:Module.finrank SeedField (lEY I)<p
 lFX:Function.Injective ((Ideal.Quotient.mk I).comp lFW)
def dual(I:Ideal dJB):Prop:=0<Module.finrank SeedField (lEY I)
def lF2(I:Ideal dJB):Fin 4→ℕ:=
 ![Module.finrank SeedField (lE1 I),Module.finrank lE7 (lE0 I),
  Module.finrank lE7 (lEZ I),Module.finrank SeedField (lEY I)]
def mass(S:Finset (Ideal dJB))(k:Fin 4):ℕ:=
 ∑I∈S,lF2 I k
def ajh(S:Finset (Ideal dJB))(cap:Fin 4→ℕ):Prop:=
 ∀k,mass S k≤cap k
def lFU(I:Ideal dJB)(P:Jet)(m:ℕ):Prop:=
 let azW:=if dual I then ⊥ else (I.comap lFD).map lFD
 ∃a:dJB,a∉I∧a*toJet P∈I^m⊔azW
def weight(s:Shape)(fee:Fin 3):Fin 4→ℕ:=
 ![![s.U,s.B-s.J,s.J,0],
  ![0,s.U,0,s.J],
  ![0,0,s.U,s.B]] fee
def dot(weight values:Fin 4→ℕ):ℕ:= ∑k,weight k*values k
def lEE(I:Ideal dJB):Prop:=
 I.IsPrime∧ringKrullDim (CoordinateRing I)=1 ∧
  Module.Finite SeedField (dJM I) ∧
  0<Module.finrank SeedField (dJM I) ∧
  Module.Finite SeedField (dJN I)
structure lEF where
 direct:Finset K
 avr:Finset (Ideal dJB)
 lFy:∀I∈avr,lEE I
def lFg(C:Finset (Ideal dJB)):ℕ:=
 ∑I∈C,Module.finrank SeedField (dJM I)
def lFh(C:Finset (Ideal dJB)):ℕ:=
 ∑I∈C,Module.finrank SeedField (dJN I)
def lEF.cost(C:lEF)(fee:Fin 3):ℕ:=
 ![lFg C.avr,lFh C.avr,C.direct.card] fee
end
end lEQ
end
section
set_option maxHeartbeats 1000000
namespace lEQ
noncomputable section
open K1 a6C dHs Polynomial
open scoped Classical
theorem fBA(z:K)(S:(Polynomial K))(G:ODE):
  lFC z S (toJet (lFw G))=lFu G S:=by
 rw[lFp]
 change (G.map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
   (eval₂RingHom (lFz z) (atX S)) (atX S.derivative) =
  G.eval₂ (evalRingHom (atX S)) (atX S.derivative)
 rw[eval₂_map]
 have h:(eval₂RingHom (lFz z) (atX S)).comp (Polynomial.mapRingHom MvPolynomial.C) =
   evalRingHom (atX S):=by
  apply RingHom.ext
  intro f
  change (f.map MvPolynomial.C).eval₂ (lFz z) (atX S)=f.eval (atX S)
  rw[eval₂_map, ←eval₂_id]
  have hc:(lFz z).comp MvPolynomial.C=RingHom.id FX:=by
   ext c
   simp[lFz]
  rw[hc]
 rw[h]
theorem lFQ{S T:Finset (Ideal dJB)}(h:S⊆T)(k:Fin 4):
  mass S k≤ mass T k:=
 Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)
theorem bgb{α:Type*}(f:α→ℕ)(A B:Finset α):
  (∑a∈A ∪ B,f a)≤(∑a∈A,f a) + ∑a∈B,f a:=by
 have h:=Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)
 omega
theorem lGg{α β:Type*}(A:Finset α)(B:α→Finset β)(f:β→ℕ):
  (∑x∈A.biUnion B,f x)≤ ∑i∈A, ∑x∈B i,f x:=by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih=>
  rw[Finset.biUnion_insert,Finset.sum_insert hi]
  exact(bgb f _ _).trans (Nat.add_le_add_left ih _)
def lFL{α:Type*}(A:Finset α)(B:α→lEF):lEF where
 direct:=A.biUnion (fun i=>(B i).direct)
 avr:=A.biUnion (fun i=>(B i).avr)
 lFy:=fun I hI=>by
  obtain⟨i,_,hi⟩:=Finset.mem_biUnion.mp hI
  exact(B i).lFy I hi
theorem lFM{α:Type*}(A:Finset α)(B:α→lEF)(fee:Fin 3):
  (lFL A B).cost fee≤ ∑i∈A,(B i).cost fee:=by
 fin_cases fee
 · exact lGg _ _ _
 · exact lGg _ _ _
 · exact Finset.card_biUnion_le
theorem lGh(A:Finset (Ideal dJB))(w:Fin 4→ℕ):
  (∑I∈A,dot w (lF2 I))=dot w (mass A):=by
 simp only[dot,mass,Finset.mul_sum]
 exact Finset.sum_comm
def lFk:lEF:=
 ⟨∅, ∅,by simp⟩
theorem lFt{S T:Finset (Ideal dJB)}{cap:Fin 4→ℕ}(hs:S⊆T)
  (ht:ajh T cap):ajh S cap:=
 fun k=>(lFQ hs k).trans (ht k)
end
end lEQ
end
section
namespace lES
noncomputable section
open K1 a6C lER Polynomial
open scoped BigOperators
def lFV(f:Equation):ℕ:=
 f.support.sup fun y=>(f.coeff y).totalDegree
structure lE3(P Q:Jet):Prop where
 left_ne:P≠0
 right_ne:Q≠0
 lFT:∀D:Jet,Irreducible D→D∣P→ ¬ D∣Q
def dKQ(z:K)(S:(Polynomial K)):Jet →+* FX:=
 eval₂RingHom (eval₂RingHom (lFz z) (atX S)) (atX S.derivative)
end
end lES
end
end
section
namespace lER
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators Classical
theorem lF9{T:Finset K}{label:K→K}(hinj:Set.InjOn label (T:Set K))
  (C:lFa)(hdeg:C.curve.totalDegree<p)
  (hcover:∀γ∈T,C.Covers (label γ)):
  T.card≤(p+1)*C.curve.totalDegree+C.points.card:=by
 classical
 let zero:=T.filter (fun γ=>lFz (label γ) C.curve=0)
 let other:=T.filter (fun γ=>lFz (label γ) C.curve≠0)
 have inj:Set.InjOn (fun γ=>dLt (label γ)) (T:Set K):=
  fun _ ha _ hb h=>hinj ha hb (dLt.injective h)
 have hzero:zero.card≤(p+1)*C.curve.totalDegree:=by
  have hcard:(zero.image (fun γ=>dLt (label γ))).card=zero.card:=
   Finset.card_image_iff.mpr (inj.mono (by exact Finset.filter_subset _ _))
  have hb:=kXA p
   C.curve.totalDegree C.curve.totalDegree (by decide) C.curve C.lFi
   (C.curve.degreeOf_le_totalDegree 0) hdeg (C.curve.degreeOf_le_totalDegree 1)
   (zero.image (fun γ=>dLt (label γ))) (by
    intro x hx
    obtain⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hx
    exact(Finset.mem_filter.mp hγ).2)
  simpa only[hcard,Nat.add_mul,Nat.one_mul,Nat.add_comm (C.curve.totalDegree)] using hb
 have hother:other.card≤C.points.card:=by
  apply Finset.card_le_card_of_injOn
   (fun γ=>(dLt (label γ),dLt (label γ)^p))
  · intro γ hγ
    have hm:=Finset.mem_filter.mp (show γ∈other from hγ)
    exact(hcover γ hm.1).resolve_left hm.2
  · intro x hx y hy h
    exact inj (Finset.mem_filter.mp (show x∈other from hx)).1
     (Finset.mem_filter.mp (show y∈other from hy)).1 (congrArg Prod.fst h)
 rw[←Finset.card_filter_add_card_filter_not (s:=T)
  (p:=fun γ=>lFz (label γ) C.curve=0)]
 exact Nat.add_le_add hzero hother
theorem lF0:Function.Injective atX:=
 (IsFractionRing.injective (Polynomial L) FX).comp
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
def lFH{ι:Type*}(I:Finset ι)(C:ι→lFa):lFa:=by
 classical
 exact⟨∏i∈I,(C i).curve,
  Finset.prod_ne_zero_iff.mpr (fun i _=>(C i).lFi),
  I.biUnion (fun i=>(C i).points)⟩
theorem lFJ{ι:Type*}(I:Finset ι)(C:ι→lFa):
  (lFH I C).curve.totalDegree≤ ∑i∈I,(C i).curve.totalDegree:=
 MvPolynomial.totalDegree_finsetProd I _
theorem lFK{ι:Type*}(I:Finset ι)(C:ι→lFa):
  (lFH I C).points.card≤ ∑i∈I,(C i).points.card:=
 Finset.card_biUnion_le
theorem lFI{ι:Type*}{I:Finset ι}{C:ι→lFa}{i:ι}
  (hi:i∈I){z:K}(hz:(C i).Covers z):
  (lFH I C).Covers z:=by
 classical
 rcases hz with h | h
 · left
   change lFz z (∏j∈I,(C j).curve)=0
   rw[map_prod]
   exact Finset.prod_eq_zero hi h
 · exact Or.inr (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
end
end lER
end
end
end Merged_Fast029
end
