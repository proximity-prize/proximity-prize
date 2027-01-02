-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart137
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace lNL
noncomputable section
open K1 a6C dHs lEQ lES
open scoped BigOperators
structure lNI(I:Ideal dJB):Prop where
 dGM:Module.Finite SeedField (lE1 I)
 ordinate:Module.Finite lE7 (lE0 I)
 mixed:Module.Finite lE7 (lEZ I)
 jets:Module.Finite SeedField (lEY I)
def lNH(P Q:Jet)(S:Finset (Ideal dJB)):Prop:=
 ∀I∈S,I.IsPrime∧ringKrullDim (CoordinateRing I)=2∧toJet P∈I∧toJet Q∈I
def lPm(s t:Shape):Fin 4→ℕ:=
 ![s.B*t.J+t.B*s.J-s.J*t.J,
  s.U*t.J+t.U*s.J,s.U*t.B+t.U*s.B,s.U*t.U]
def lO9(x y:ℕ):Fin 4→ℕ:= ![y,x,2*x*y,x*x]
end
end lNL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace lNL
noncomputable section
open K1 a6C dHs lEQ lES Polynomial
open scoped BigOperators Classical
section
theorem lOQ{S:Finset (Ideal dJB)}{I:Ideal dJB}(hI:I∈S)
  (k:Fin 4):lF2 I k≤ mass S k:=
 Finset.single_le_sum (f:=fun J=>lF2 J k) (fun _ _=>Nat.zero_le _) hI
private theorem lOo(z:K)(R:(Polynomial K))(f:(Polynomial FX)):
  lFC z R (lFW f)=f.eval (atX R):=by
 have hC:(lFC z R).comp MvPolynomial.C=RingHom.id FX:=
  RingHom.ext fun c=>by simp[lFC]
 have hY:lFC z R (MvPolynomial.X 2)=atX R:=by simp[lFC]
 change lFC z R (f.eval₂ MvPolynomial.C (MvPolynomial.X 2))=f.eval (atX R)
 rw[Polynomial.hom_eval₂,hC,hY,Polynomial.eval₂_id]
theorem lPd{I:Ideal dJB}(hI:I.IsPrime)
  (hn:¬ Function.Injective ((Ideal.Quotient.mk I).comp lFW))
  {z z':K}{R R':(Polynomial K)}(h:lEV I z R)(h':lEV I z' R'):atX R=atX R':=by
 let:I.IsPrime:=hI
 let φ:=(Ideal.Quotient.mk I).comp lFW
 let J:=RingHom.ker φ
 have hJ:J.IsMaximal:=
  (RingHom.ker_isPrime φ).isMaximal_of_ne_bot
   (fun eq=>hn ((RingHom.injective_iff_ker_eq_bot φ).mpr eq))
 have heval {w:K} {S:(Polynomial K)} (hS:lEV I w S):
   J≤RingHom.ker (evalRingHom (atX S)):=by
  intro f hf
  have hm:lFW f∈I:=Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hf)
  exact RingHom.mem_ker.mpr ((lOo w S f).symm.trans (RingHom.mem_ker.mp (hS hm)))
 have heq:=hJ.eq_of_le (RingHom.ker_ne_top _) (heval h)
 have hlin:(Polynomial.X (R:=FX)-Polynomial.C (atX R))∈J:=by
  rw[heq]
  apply RingHom.mem_ker.mpr
  simp
 have hv:=RingHom.mem_ker.mp (heval h' hlin)
 simpa[sub_eq_zero,eq_comm] using hv
end
section
def c3:Prop:=
 ∀P Q:Jet,lE3 P Q →
  ∃S:Finset (Ideal dJB),lNH P Q S ∧
   ∀z R,gbv P z R=0→ gbv Q z R=0→ ∃I∈S,lEV I z R
def c4:Prop:=
 ∀P Q:Jet,lE3 P Q→ ∀s t,
  s.J≤ s.B→t.J≤t.B→lE5 P s→lE5 Q t →
  ∀S,lNH P Q S →
   (∀I∈S,lNI I)∧ajh S (lPm s t)
def c6:Prop:=
 ∀I:Ideal dJB,I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  lNI I→lF2 I 0=0 →
  ∃C:lER.lFa,C.curve.totalDegree≤lF2 I 2 ∧
   C.points.card≤lF2 I 3∧ ∀z R,lEV I z R→ C.Covers z
end
end
end lNL
end
section
namespace lNQ
noncomputable section
open a6C dHs lEQ Polynomial
open lER (Slice)
abbrev dHM:Slice→Type
 | .seed | .jets=>SeedField
 | .ordinate | .mixed=>lE7
instance (s:Slice):Field (dHM s):=by
 cases s<;>infer_instance
abbrev Plane(F:Type) [Field F]:=MvPolynomial (Fin 2) F
def lOW(mixed:Bool):lE6 →ₐ[lE7] Plane lE7:=
 MvPolynomial.aeval
  ![MvPolynomial.C (lGe 2)-MvPolynomial.C (lGe 0)*MvPolynomial.X 0,
   MvPolynomial.X 0,
   MvPolynomial.C (lGe 3) -
    MvPolynomial.C (if mixed then lGe 1 else 0)*MvPolynomial.X 1,
   MvPolynomial.X 1]
def lPI:(s:Slice)→dJB →+* Plane (dHM s)
 | .seed=>lFP
 | .ordinate=>(lOW false).toRingHom.comp lF1
 | .mixed=>(lOW true).toRingHom.comp lF1
 | .jets=>lFO
abbrev lNW(s:Slice) (I:Ideal dJB):=
 CoordinateRing (I.map (lPI s))
end
end lNQ
end
section
set_option autoImplicit false
namespace lNO
noncomputable section
open K1 a6C dHs lEQ
open lER (Slice)
def dHM:Slice→Type
 | .seed | .jets=>SeedField
 | .ordinate | .mixed=>lE7
instance (s:Slice):Field (dHM s):=by
 cases s<;>unfold dHM<;>infer_instance
def coefficients(s:Slice):FX →+* dHM s:=
 match s with
 | .seed | .jets=>algebraMap FX SeedField
 | .ordinate | .mixed=>algebraMap FX lE7
abbrev Plane(F:Type) [Field F]:=MvPolynomial (Fin 2) F
def lPt(s:Slice):Fin 2→Plane (dHM s):=
 match s with
 | .seed=>fun i=>MvPolynomial.C (dIt i)
 | .ordinate | .mixed=>
  ![MvPolynomial.C (lGe 2)-MvPolynomial.C (lGe 0)*MvPolynomial.X 0,
   MvPolynomial.X 0]
 | .jets=>MvPolynomial.X
def lPb(s:Slice):Plane (dHM s):=
 match s with
 | .seed=>MvPolynomial.X 0
 | .ordinate=>MvPolynomial.C (lGe 3)
 | .mixed=>MvPolynomial.C (lGe 3)-MvPolynomial.C (lGe 1)*MvPolynomial.X 1
 | .jets=>MvPolynomial.C (dIt 0)
def lOi(s:Slice):Plane (dHM s):=
 match s with
 | .jets=>MvPolynomial.C (dIt 1)
 | .seed | .ordinate | .mixed=>MvPolynomial.X 1
def lN9(s:Slice):Fin 4→Plane (dHM s):=
 ![lPt s 0,lPt s 1,lPb s,lOi s]
def fB1(s:Slice):dJB →+* Plane (dHM s):=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (coefficients s)) (lN9 s)
def lPp(s:Slice):Jet →+* Plane (dHM s):=(fB1 s).comp toJet
def lNV(s:Slice):Prop:=
 ∀I:Ideal dJB,I.IsPrime →
  I.map (fB1 s)= ⊤ ∨
   (I.map (fB1 s)).IsPrime∧(I.map (fB1 s)).comap (fB1 s)=I
structure lNU{F:Type} [Field F] (P Q:Plane F):Prop where
 left_ne:P≠0
 right_ne:Q≠0
 lFT:∀D:Plane F,Irreducible D→D∣P→ ¬ D∣Q
def lNT(s:Slice)(d:Shape)(P:Plane (dHM s)):Prop:=
 match s with
 | .seed=>P.totalDegree≤d.B∧P.degreeOf 1≤d.J
 | .ordinate=>P.degreeOf 0≤d.U∧P.degreeOf 1≤d.J
 | .mixed=>P.degreeOf 0≤d.U∧P.degreeOf 1≤d.B
 | .jets=>P.totalDegree≤d.U
abbrev lNS{F:Type} [Field F] (P Q:Plane F):=
 Plane F ⧸ Ideal.span ({P,Q}:Set (Plane F))
def lNE{F:Type} [Field F](P Q:Plane F)(n:ℕ):Prop:=
 Module.Finite F (lNS P Q)∧Module.finrank F (lNS P Q)≤n
end
end lNO
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace lNQ
noncomputable section
open a6C dHs lEQ lNL Polynomial
open lER (Slice)
open scoped BigOperators
private def lOV(mixed:Bool):Ideal lE6:=
 Ideal.span {lF4,(if mixed then lF3 else
  MvPolynomial.X 2-MvPolynomial.C (lGe 3))}
private def lOy:Plane lE7 →ₐ[lE7] lE6:=
 MvPolynomial.rename ![1,3]
private theorem lOY(mixed:Bool):Function.Surjective (lOW mixed):=by
 have h:(lOW mixed).comp lOy=AlgHom.id _ _:=by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i<;>simp[lOW,lOy]
 intro q
 exact⟨lOy q,DFunLike.congr_fun h q⟩
private theorem lOX(mixed:Bool):
  RingHom.ker (lOW mixed).toRingHom=lOV mixed:=by
 let π:=Ideal.Quotient.mkₐ lE7 (lOV mixed)
 have hconst (a:lE7):
   π (MvPolynomial.C a)=algebraMap lE7 (lE6 ⧸ lOV mixed) a:=
  π.commutes a
 have hseed:π lF4=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have hjet:π (if mixed then lF3 else
   MvPolynomial.X 2-MvPolynomial.C (lGe 3))=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have h:(π.comp lOy).comp (lOW mixed)=π:=by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp[lOW,lOy]
    simp only[lF4,map_sub,map_add,map_mul,hconst] at hseed
    linear_combination -hseed
  · simp[lOW,lOy]
  · cases mixed<;>simp[lOW,lOy]
    · simp only[Bool.false_eq_true,ite_false,map_sub,hconst] at hjet
      linear_combination -hjet
    · simp only[ite_true,lF3,map_sub,map_add,map_mul,hconst] at hjet
      linear_combination -hjet
  · simp[lOW,lOy]
 apply le_antisymm
 · intro q hq
   have hq':lOW mixed q=0:=hq
   have he:=DFunLike.congr_fun h q
   simp only[AlgHom.comp_apply,hq',map_zero] at he
   exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
 · apply Ideal.span_le.mpr
   intro q hq
   simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hq
   rcases hq with rfl | rfl
   · change lOW mixed lF4=0
     simp[lF4,lOW]
   · change lOW mixed (if mixed then lF3 else _)=0
     cases mixed<;>simp[lF3,lOW]
private def lO1(mixed:Bool)(I:Ideal dJB):
  CoordinateRing (I.map lF1⊔lOV mixed) ≃ₐ[lE7]
   CoordinateRing (I.map ((lOW mixed).toRingHom.comp lF1)):=by
 let e:=lOW mixed
 let J:=I.map lF1
 let J':=J.map e.toRingHom
 have he:Function.Surjective e.toRingHom:=lOY mixed
 have hh:J'.comap e.toRingHom=J⊔lOV mixed:=by
  change (J.map e.toRingHom).comap e.toRingHom=_
  rw[Ideal.comap_map_of_surjective _ he, ←RingHom.ker_eq_comap_bot]
  exact congrArg (J ⊔ ·) (lOX mixed)
 let g:=Ideal.quotientMapₐ J' e hh.ge
 have hg:Function.Bijective g:=⟨Ideal.quotientMap_injective' (H:=hh.ge) hh.le,
  Ideal.quotientMap_surjective (H:=hh.ge) he⟩
 change CoordinateRing (J⊔lOV mixed) ≃ₐ[lE7]
  CoordinateRing (I.map (e.toRingHom.comp lF1))
 rw[←Ideal.map_map]
 exact AlgEquiv.ofBijective g hg
def lPc(I:Ideal dJB):
  lE0 I ≃ₐ[lE7] lNW .ordinate I:=
 lO1 false I
def lO6(I:Ideal dJB):
  lEZ I ≃ₐ[lE7] lNW .mixed I:=
 lO1 true I
end
end lNQ
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace lNO
noncomputable section
open K1 a6C dHs lES Polynomial
open lER (Slice)
theorem toJet_seed(A:Seeds):toJet (C (C A))=dLk (dLl A):=by
 simp[toJet,toRoot]
theorem toJet_ordinate:toJet (C (Polynomial.X (R:=Seeds)))=MvPolynomial.X 2:=by
 simp[toJet,toRoot,dLk]
theorem toJet_derivative:toJet (Polynomial.X (R:=Equation))=MvPolynomial.X 3:=by
 simp[toJet]
private def lOz:dJB →+* Jet:=
 MvPolynomial.eval₂Hom (C.comp (C.comp MvPolynomial.C))
  ![C (C (MvPolynomial.X 0)),C (C (MvPolynomial.X 1)),C Polynomial.X,Polynomial.X]
private theorem lOA:
  lOz.comp (dLk.comp dLl) =
   (C:Equation →+* Jet).comp (C:Seeds →+* Equation):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lOz,dLk,dLl]
 · intro i
   fin_cases i<;>simp[lOz,dLk,dLl]
private theorem lOP:lOz.comp toJet=RingHom.id Jet:=by
 apply Polynomial.ringHom_ext
 · intro A
   change ((lOz.comp toJet).comp (C:Equation →+* Jet)) A=(C:Equation →+* Jet) A
   suffices h:(lOz.comp toJet).comp (C:Equation →+* Jet)=C from
    RingHom.congr_fun h A
   apply Polynomial.ringHom_ext
   · intro B
     change lOz (toJet (C (C B)))=C (C B)
     rw[toJet_seed]
     exact RingHom.congr_fun lOA B
   · simp[RingHom.comp_apply,toJet_ordinate,lOz]
 · simp[RingHom.comp_apply,toJet_derivative,lOz]
private theorem lPn:toJet.comp lOz=RingHom.id dJB:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lOz,toJet_seed,dLk,dLl]
 · intro i
   fin_cases i<;>simp[lOz,toJet_seed,toJet_ordinate,toJet_derivative,
    dLk,dLl]
private def lOF:Jet ≃+* dJB:=
 { toJet with
   invFun:=lOz
   left_inv:=RingHom.congr_fun lOP
   right_inv:=RingHom.congr_fun lPn }
private theorem lPW{A T:Type} [CommRing A][IsDomain A]
  [CommRing T][Nontrivial T](g:A →+* T)
  (ht:∀I:Ideal A,I.IsPrime →
   I.map g= ⊤ ∨ (I.map g).IsPrime∧(I.map g).comap g=I):
  Function.Injective g:=by
 have h:=ht ⊥ Ideal.isPrime_bot
 rw[Ideal.map_bot] at h
 exact(RingHom.injective_iff_ker_eq_bot g).mpr (h.resolve_left bot_ne_top).2
private theorem lO4{R A T:Type}
  [CommRing R][IsDomain R][UniqueFactorizationMonoid R]
  [CommRing A][IsDomain A][UniqueFactorizationMonoid A]
  [CommRing T][IsDomain T][UniqueFactorizationMonoid T]
  (e:R ≃+* A)(g:A →+* T)
  (ht:∀I:Ideal A,I.IsPrime →
   I.map g= ⊤ ∨ (I.map g).IsPrime∧(I.map g).comap g=I)
  (P Q:R)(hP:P≠0)(hQ:Q≠0)
  (hcop:∀a:R,Irreducible a→a∣P→ ¬ a∣Q):
  let f:=g.comp e.toRingHom
  f P≠0∧f Q≠0∧ ∀D:T,Irreducible D→D∣f P→ ¬ D∣f Q:=by
 let f:=g.comp e.toRingHom
 change f P≠0∧f Q≠0∧ ∀D:T,Irreducible D→D∣f P→ ¬ D∣f Q
 have hf:Function.Injective f:=(lPW g ht).comp e.injective
 refine⟨(map_ne_zero_iff f hf).mpr hP,(map_ne_zero_iff f hf).mpr hQ, ?_⟩
 intro D hD hdP hdQ
 have hprime:=hD.prime
 have hex:∀B:R,B≠0→D∣f B→ ∃a:R,Irreducible a∧a∣B∧D∣f a:=by
  intro B
  induction B using WfDvdMonoid.induction_on_irreducible with
  | zero=>simp
  | unit B hB=>
   intro _ h
   exact(hD.not_isUnit (isUnit_of_dvd_unit h (hB.map f))).elim
  | mul B a hB ha ih=>
   intro _ h
   rw[map_mul] at h
   rcases hprime.dvd_mul.mp h with h | h
   · exact⟨a,ha,dvd_mul_right a B,h⟩
   · obtain⟨b,hb,hba,hbd⟩:=ih hB h
     exact⟨b,hb,hba.trans ⟨a,mul_comm a B⟩,hbd⟩
 obtain⟨a,ha,haP,hDa⟩:=hex P hP hdP
 have ha':Irreducible (e a):=ha.map e.toMulEquiv
 let I:Ideal A:=Ideal.span {e a}
 have hI:I.IsPrime:=Ideal.isPrime_span_singleton_of_prime ha'.prime
 have hspan:I.map g=Ideal.span {f a}:=by
  change (Ideal.span {e a}).map g=_
  rw[Ideal.map_span,Set.image_singleton]
  rfl
 have hnt:I.map g≠ ⊤ := by
  rw[hspan]
  exact fun h=>hD.not_isUnit (isUnit_of_dvd_unit hDa (Ideal.span_singleton_eq_top.mp h))
 have htrans:=(ht I hI).resolve_left hnt
 have hJ:(Ideal.span {f a}).IsPrime:=hspan ▸ htrans.1
 have hfa:f a≠0:=(map_ne_zero_iff f hf).mpr ha.ne_zero
 have haf:Prime (f a):=(Ideal.span_singleton_prime hfa).mp hJ
 have had:f a∣D:=(hD.associated_of_dvd haf.irreducible hDa).dvd'
 have hQmem:e Q∈I:=by
  rw[←htrans.2]
  change f Q∈I.map g
  rw[hspan,Ideal.mem_span_singleton]
  exact had.trans hdQ
 have hdiv:e a∣e Q:=Ideal.mem_span_singleton.mp hQmem
 exact hcop a ha haP ((map_dvd_iff e).mp hdiv)
theorem lPr(s:Slice)(ht:lNV s)(P Q:Jet)
  (hp:lE3 P Q):lNU (lPp s P) (lPp s Q):=by
 let:CommRing Equation:= @AddMonoidAlgebra.commRing Seeds ℕ inferInstance _
 let:CommRing Jet:= @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
 let:UniqueFactorizationMonoid FX:=PrincipalIdealRing.to_uniqueFactorizationMonoid
 let:UniqueFactorizationMonoid dJB:=MvPolynomial.uniqueFactorizationMonoid (Fin 4)
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid (Plane (dHM s)):=
  MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 obtain⟨hP,hQ,hcop⟩:=
  lO4 lOF (fB1 s) ht P Q hp.left_ne hp.right_ne hp.lFT
 exact⟨hP,hQ,hcop⟩
end
end lNO
end
section
set_option maxHeartbeats 1500000
namespace lNO
noncomputable section
open K1 a6C dHs lEQ Polynomial
open lER (Slice)
open scoped BigOperators
private abbrev af4(s:Slice):=
 (MvPolynomial.C:dHM s →+* Plane (dHM s)).comp (coefficients s)
private theorem lOp(s:Slice)(A:Seeds):
  lPp s (C (C A))=MvPolynomial.eval₂Hom (af4 s) (lPt s) A:=by
 have h:(fB1 s).comp (dLk.comp dLl) =
   MvPolynomial.eval₂Hom (af4 s) (lPt s):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[dLl,dLk,fB1,MvPolynomial.eval₂Hom_C]
  · intro i
    fin_cases i<;>simp[dLl,dLk,fB1,lN9,MvPolynomial.eval₂Hom_X']
 change fB1 s (toJet (C (C A)))=_
 rw[toJet_seed]
 exact RingHom.congr_fun h A
private theorem lOr(s:Slice):
  lPp s (C (Polynomial.X (R:=Seeds)))=lPb s:=by
 simp[lPp,toJet_ordinate,fB1,lN9]
private theorem lOq(s:Slice):
  lPp s (Polynomial.X (R:=Equation))=lOi s:=by
 simp[lPp,toJet_derivative,fB1,lN9]
private theorem lPO{F ι:Type} [Field F](D:Plane F→ℕ)
  (h0:D 0=0)(hadd:∀f g,D (f+g)≤ max (D f) (D g))
  (T:Finset ι)(a:ι→Plane F)(N:ℕ)(h:∀i∈T,D (a i)≤N):
  D (∑i∈T,a i)≤N:=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp[h0]
 | @insert i T hi ih=>
  rw[Finset.sum_insert hi]
  exact(hadd _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
   (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))
private theorem lOg(s:Slice)(P:Jet)(d:Shape)(h:lE5 P d)
  (D:Plane (dHM s)→ℕ)(h0:D 0=0)(h1:D 1=0)
  (hadd:∀f g,D (f+g)≤ max (D f) (D g))
  (hmul:∀f g,D (f*g)≤D f+D g)
  (hpow:∀f n,D (f^n)≤n*D f)
  (hconst:∀a:dHM s,D (MvPolynomial.C a)=0)
  (u e j N:ℕ)
  (hu:∀i,D (lPt s i)≤u)
  (he:D (lPb s)≤e)(hj:D (lOi s)≤j)
  (hN:∀v y,y+v≤d.B→v≤d.J→d.U*u+y*e+v*j≤N):
  D (lPp s P)≤N:=by
 classical
 have hseed (A:Seeds):D (lPp s (C (C A)))≤A.totalDegree*u:=by
  rw[lOp]
  conv_lhs=>rw[A.as_sum]
  rw[map_sum]
  apply lPO D h0 hadd
  intro m hm
  rw[MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial]
  apply(hmul _ _).trans
  rw[show af4 s (A.coeff m) =
   MvPolynomial.C (coefficients s (A.coeff m)) from rfl,hconst,zero_add]
  unfold Finsupp.prod
  refine(m.support.apply_prod_le_sum_apply D (by rw[h1]) hmul).trans ?_
  calc
   _≤ ∑i∈m.support,m i*u:=
    Finset.sum_le_sum fun i _=>(hpow _ _).trans (Nat.mul_le_mul_left _ (hu i))
   _=m.degree*u:=by rw[←Finset.sum_mul,Finsupp.degree_apply]
   _≤_:=Nat.mul_le_mul_right u (MvPolynomial.le_totalDegree hm)
 conv_lhs=>rw[P.as_sum_support_C_mul_X_pow]
 rw[map_sum]
 apply lPO D h0 hadd
 intro v hv
 rw[map_mul,map_pow,lOq]
 refine(hmul _ _).trans ?_
 have hv':=(hpow (lOi s) v).trans (Nat.mul_le_mul_left v hj)
 have hc:D (lPp s (C (P.coeff v)))≤N-v*j:=by
  conv_lhs=>rw[(P.coeff v).as_sum_support_C_mul_X_pow]
  rw[map_sum,map_sum]
  apply lPO D h0 hadd
  intro y hy
  rw[map_mul,map_mul,map_pow,map_pow,lOr]
  have hrow:=h v y (mem_support_iff.mp hy)
  have hs:=(hseed ((P.coeff v).coeff y)).trans (Nat.mul_le_mul_right u hrow.2.2)
  have ht:=(hpow (lPb s) y).trans (Nat.mul_le_mul_left y he)
  have hn:=hN v y hrow.1 hrow.2.1
  exact(hmul _ _).trans (by omega)
 obtain⟨y,hy⟩:=support_nonempty.mpr (mem_support_iff.mp hv)
 have hrow:=h v y (mem_support_iff.mp hy)
 have hn:=hN v y hrow.1 hrow.2.1
 omega
private theorem lPU(s:Slice)(P:Jet)(d:Shape)(h:lE5 P d)
  (u e j N:ℕ)
  (hu:∀i,(lPt s i).totalDegree≤u)
  (he:(lPb s).totalDegree≤e)(hj:(lOi s).totalDegree≤j)
  (hN:∀v y,y+v≤d.B→v≤d.J→d.U*u+y*e+v*j≤N):
  (lPp s P).totalDegree≤N:=
 lOg s P d h MvPolynomial.totalDegree MvPolynomial.totalDegree_zero
  MvPolynomial.totalDegree_one MvPolynomial.totalDegree_add MvPolynomial.totalDegree_mul
  MvPolynomial.totalDegree_pow MvPolynomial.totalDegree_C u e j N hu he hj hN
private theorem lOf(i:Fin 2)(s:Slice)(P:Jet)(d:Shape)(h:lE5 P d)
  (u e j N:ℕ)
  (hu:∀a,(lPt s a).degreeOf i≤u)
  (he:(lPb s).degreeOf i≤e)(hj:(lOi s).degreeOf i≤j)
  (hN:∀v y,y+v≤d.B→v≤d.J→d.U*u+y*e+v*j≤N):
  (lPp s P).degreeOf i≤N:=
 lOg s P d h (MvPolynomial.degreeOf i) (MvPolynomial.degreeOf_zero i)
  (MvPolynomial.degreeOf_one i) (MvPolynomial.degreeOf_add_le i) (MvPolynomial.degreeOf_mul_le i)
  (MvPolynomial.degreeOf_pow_le i) (fun a=>MvPolynomial.degreeOf_C a i) u e j N hu he hj hN
private theorem lPD:
  (MvPolynomial.C (lGe 2) -
   MvPolynomial.C (lGe 0)*MvPolynomial.X (0:Fin 2)).totalDegree≤1:=
 (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
  ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
private theorem lPf:
  (MvPolynomial.C (lGe 3) -
   MvPolynomial.C (lGe 1)*MvPolynomial.X (1:Fin 2)).totalDegree≤1:=
 (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
  ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
theorem lPq(s:Slice)(P:Jet)(d:Shape)(h:lE5 P d):
  lNT s d (lPp s P):=by
 classical
 have seed_deg0:∀i,(lPt .ordinate i).degreeOf 0≤1:=by
  rw[Fin.forall_fin_two]
  constructor
  · apply(MvPolynomial.degreeOf_le_totalDegree _ _).trans
    simpa only[lPt,Matrix.cons_val_zero] using lPD
  · simp[lPt]
 have seed_deg1:∀i,(lPt .ordinate i).degreeOf 1≤0:=by
  rw[Fin.forall_fin_two]
  constructor
  · change (MvPolynomial.C (lGe 2) -
      MvPolynomial.C (lGe 0)*MvPolynomial.X (0:Fin 2)).degreeOf 1≤0
    apply(MvPolynomial.degreeOf_sub_le _ _ _).trans
    apply max_le
    · simp
    · exact(MvPolynomial.degreeOf_mul_le _ _ _).trans (by simp[MvPolynomial.degreeOf_X])
  · simp[lPt,MvPolynomial.degreeOf_X]
 have ordinate_deg0:(lPb .mixed).degreeOf 0≤0:=by
  change (MvPolynomial.C (lGe 3) -
   MvPolynomial.C (lGe 1)*MvPolynomial.X (1:Fin 2)).degreeOf 0≤0
  apply(MvPolynomial.degreeOf_sub_le _ _ _).trans
  apply max_le
  · simp
  · exact(MvPolynomial.degreeOf_mul_le _ _ _).trans (by simp[MvPolynomial.degreeOf_X])
 cases s
 · refine⟨lPU .seed P d h 0 1 1 d.B ?_ (by simp[lPb])
     (by simp[lOi]) (by intro v y hB hJ;omega),
    lOf 1 .seed P d h 0 0 1 d.J ?_
     (by simp[lPb,MvPolynomial.degreeOf_X])
     (by simp[lOi]) (by intro v y hB hJ;omega)⟩
   all_goals intro i;fin_cases i<;>simp[lPt]
 · exact⟨lOf 0 .ordinate P d h 1 0 0 d.U seed_deg0
     (by simp[lPb]) (by simp[lOi,MvPolynomial.degreeOf_X])
     (by intro v y hB hJ;omega),
    lOf 1 .ordinate P d h 0 0 1 d.J seed_deg1
     (by simp[lPb]) (by simp[lOi]) (by intro v y hB hJ;omega)⟩
 · exact⟨lOf 0 .mixed P d h 1 0 0 d.U seed_deg0 ordinate_deg0
     (by simp[lOi,MvPolynomial.degreeOf_X]) (by intro v y hB hJ;omega),
    lOf 1 .mixed P d h 0 1 1 d.B seed_deg1
     ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (by simpa only[lPb] using lPf))
     (by simp[lOi]) (by intro v y hB hJ;omega)⟩
 · exact lPU .jets P d h 1 0 0 d.U (by simp[lPt])
    (by simp[lPb]) (by simp[lOi]) (by intro v y hB hJ;omega)
end
end lNO
end
section
set_option maxHeartbeats 1000000
namespace lNO
noncomputable section
section
open K1 a6C dHs lEQ
section LinearCuts
variable{k:Type} [CommRing k]
private abbrev Four(F:Type)[CommSemiring F]:=MvPolynomial (Fin 4) F
private def lOb(a b u v:k):Fin 4→MvPolynomial (Fin 2) k:=
 ![MvPolynomial.C u-MvPolynomial.C a*MvPolynomial.X 0,MvPolynomial.X 0,
  MvPolynomial.C v-MvPolynomial.C b*MvPolynomial.X 1,MvPolynomial.X 1]
private def cutMap(a b u v:k):Four k →ₐ[k] MvPolynomial (Fin 2) k:=
 MvPolynomial.aeval (lOb a b u v)
private def lPy(a u:k):Four k:=
 MvPolynomial.X (0:Fin 4)+MvPolynomial.C a*MvPolynomial.X 1-MvPolynomial.C u
private def lOE(b v:k):Four k:=
 MvPolynomial.X (2:Fin 4)+MvPolynomial.C b*MvPolynomial.X 3-MvPolynomial.C v
private def lOZ(a b u v:k):Ideal (Four k):=
 Ideal.span {lPy a u,lOE b v}
private theorem lOe(a b u v:k):Function.Surjective (cutMap a b u v):=by
 let restore:MvPolynomial (Fin 2) k →ₐ[k] Four k:=MvPolynomial.aeval ![MvPolynomial.X 1,MvPolynomial.X 3]
 have h:(cutMap a b u v).comp restore=AlgHom.id k _:=by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i<;>simp[cutMap,lOb,restore]
 intro f
 exact⟨restore f,AlgHom.congr_fun h f⟩
private theorem lOc(a b u v:k):
  RingHom.ker (cutMap a b u v).toRingHom=lOZ a b u v:=by
 let q:=Ideal.Quotient.mkₐ k (lOZ a b u v)
 let restore:MvPolynomial (Fin 2) k →ₐ[k] (Four k ⧸ lOZ a b u v):=
  MvPolynomial.aeval ![q (MvPolynomial.X 1),q (MvPolynomial.X 3)]
 have hs:q (lPy a u)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
 have hj:q (lOE b v)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
 have h:restore.comp (cutMap a b u v)=q:=by
  apply MvPolynomial.algHom_ext
  intro i
  rw[AlgHom.comp_apply,cutMap,MvPolynomial.aeval_X]
  fin_cases i
  · rw[show lOb a b u v (⟨0,by decide⟩:Fin 4) =
     MvPolynomial.C u-MvPolynomial.C a*MvPolynomial.X 0 from rfl]
    simp only[map_sub,map_mul,restore,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
     Matrix.cons_val_zero]
    apply sub_eq_iff_eq_add.mpr
    symm
    apply sub_eq_zero.mp
    change q (MvPolynomial.X (0:Fin 4))+_-_=0
    simpa only[lPy,map_sub,map_add,map_mul, ←MvPolynomial.algebraMap_eq,
     AlgHom.commutes] using hs
  · rw[show lOb a b u v (⟨1,by decide⟩:Fin 4)=MvPolynomial.X 0 from rfl]
    simp[restore]
  · rw[show lOb a b u v (⟨2,by decide⟩:Fin 4) =
     MvPolynomial.C v-MvPolynomial.C b*MvPolynomial.X 1 from rfl]
    simp only[map_sub,map_mul,restore,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
     Matrix.cons_val_one,Matrix.cons_val_zero]
    apply sub_eq_iff_eq_add.mpr
    symm
    apply sub_eq_zero.mp
    change q (MvPolynomial.X (2:Fin 4))+_-_=0
    simpa only[lOE,map_sub,map_add,map_mul, ←MvPolynomial.algebraMap_eq,
     AlgHom.commutes] using hj
  · rw[show lOb a b u v (⟨3,by decide⟩:Fin 4)=MvPolynomial.X 1 from rfl]
    simp[restore]
 apply le_antisymm
 · intro x hx
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   have hx':=AlgHom.congr_fun h x
   have hx0:cutMap a b u v x=0:=RingHom.mem_ker.mp hx
   rw[AlgHom.comp_apply,hx0,map_zero] at hx'
   exact hx'.symm
 · apply Ideal.span_le.mpr
   intro x hx
   apply RingHom.mem_ker.mpr
   rcases (Set.mem_insert_iff.mp hx) with rfl | hx
   · simp[cutMap,lOb,lPy, ←MvPolynomial.algebraMap_eq]
   · obtain rfl:=Set.mem_singleton_iff.mp hx
     simp[cutMap,lOb,lOE, ←MvPolynomial.algebraMap_eq]
private def lOa{F:Type} [CommRing F](g:F →+* k)
  (I:Ideal (MvPolynomial (Fin 4) F))(a b u v:k):
  (Four k ⧸ (I.map (MvPolynomial.map g)⊔lOZ a b u v)) ≃ₐ[k]
   (MvPolynomial (Fin 2) k ⧸ I.map ((cutMap a b u v).toRingHom.comp (MvPolynomial.map g))):=by
 let cut:=cutMap a b u v
 let J:=I.map (cut.toRingHom.comp (MvPolynomial.map g))
 have h:I.map (MvPolynomial.map g)⊔lOZ a b u v=J.comap cut.toRingHom:=by
  unfold J
  rw[←Ideal.map_map,Ideal.comap_map_of_surjective cut.toRingHom (lOe a b u v)]
  exact congrArg (I.map (MvPolynomial.map g) ⊔ ·) (lOc a b u v).symm
 let f:=Ideal.quotientMapₐ J cut h.le
 exact AlgEquiv.ofBijective f
  ⟨Ideal.quotientMap_injective' (H:=h.le) h.ge,
   Ideal.quotientMap_surjective (H:=h.le) (lOe a b u v)⟩
private theorem lOd{F:Type} [CommRing F](g:F →+* k)(a b u v:k):
  (cutMap a b u v).toRingHom.comp (MvPolynomial.map g) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp g) (lOb a b u v):=by
 apply RingHom.ext
 intro p
 change MvPolynomial.aeval (lOb a b u v) (MvPolynomial.map g p)=_
 rw[MvPolynomial.aeval_eq_eval₂Hom,MvPolynomial.eval₂Hom_map_hom,MvPolynomial.algebraMap_eq]
end LinearCuts
def lPc(I:Ideal dJB):
  lE0 I ≃ₐ[lE7] (Plane lE7 ⧸ I.map (fB1 .ordinate)):=by
 have hcoords:lOb (lGe 0) (0:lE7)
   (lGe 2) (lGe 3)=lN9 .ordinate:=by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change MvPolynomial.C (lGe 3) -
     MvPolynomial.C (0:lE7)*MvPolynomial.X (1:Fin 2) =
      MvPolynomial.C (lGe 3)
    simp
  · rfl
 have hmap:(cutMap (lGe 0) 0 (lGe 2) (lGe 3)).toRingHom.comp
   (MvPolynomial.map (algebraMap FX lE7))=fB1 .ordinate:=by
  rw[lOd,hcoords]
  rfl
 rw[←hmap]
 have hline:lOE (0:lE7) (lGe 3) =
   MvPolynomial.X (2:Fin 4)-MvPolynomial.C (lGe 3):=by
  simp[lOE,MvPolynomial.C_0]
 have hsrc:I.map lF1⊔Ideal.span
   {lF4,MvPolynomial.X 2-MvPolynomial.C (lGe 3)} =
   I.map (MvPolynomial.map (algebraMap FX lE7)) ⊔
    lOZ (lGe 0) 0 (lGe 2) (lGe 3):=by
  unfold lOZ
  rw[hline]
  rfl
 exact(Ideal.quotientEquivAlgOfEq lE7 hsrc).trans
  (lOa (algebraMap FX lE7) I (lGe 0) 0 (lGe 2)
   (lGe 3))
def lO6(I:Ideal dJB):
  lEZ I ≃ₐ[lE7] (Plane lE7 ⧸ I.map (fB1 .mixed)):=by
 have hcoords:lOb (lGe 0) (lGe 1)
   (lGe 2) (lGe 3)=lN9 .mixed:=by
  funext i
  fin_cases i<;>rfl
 have hmap:(cutMap (lGe 0) (lGe 1) (lGe 2)
   (lGe 3)).toRingHom.comp (MvPolynomial.map (algebraMap FX lE7)) =
   fB1 .mixed:=by
  rw[lOd,hcoords]
  rfl
 rw[←hmap]
 exact lOa (algebraMap FX lE7) I (lGe 0) (lGe 1)
  (lGe 2) (lGe 3)
end
section
open a6C dHs lNL
open lER (Slice)
open scoped BigOperators
private theorem lPQ{k R ι:Type} [Field k][CommRing R][Algebra k R]
  (L:Ideal R)(J:ι→Ideal R)(qs:Finset ι)[Module.Finite k (R ⧸ L)]
  (hcont:∀q∈qs,L≤J q)
  (hprime:∀q∈qs,J q= ⊤ ∨ (J q).IsPrime)
  (hdisjoint:∀q∈qs, ∀r∈qs,J q≠ ⊤ → J r≠ ⊤ → J q=J r→ q=r):
  (∑q∈qs,Module.finrank k (R ⧸ J q))≤Module.finrank k (R ⧸ L):=by
 classical
 let T:=qs.filter fun q=>J q≠ ⊤
 let J':T→Ideal R:=fun q=>J q
 have hT (q:T):(q:ι)∈qs:=(Finset.mem_filter.mp q.property).1
 have hne (q:T):J q≠ ⊤ := (Finset.mem_filter.mp q.property).2
 have hle (q:T):L≤J q:=hcont q (hT q)
 let(q:T):Module.Finite k (R ⧸ J' q):=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ k (hle q)).toLinearMap
   (Ideal.Quotient.factor_surjective (hle q))
 have hJM (q:T):(J q).IsMaximal:=by
  let:(J' q).IsPrime:=(hprime q (hT q)).resolve_left (hne q)
  let:IsArtinianRing (R ⧸ J' q):=IsArtinianRing.of_finite k _
  exact Ideal.Quotient.maximal_of_isField (J' q) (IsArtinianRing.isField_of_isDomain _)
 have hcop:Pairwise fun q r=>IsCoprime (J' q) (J' r):=by
  intro q r hqr
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply(hJM q).coprime_of_ne
  · exact hJM r
  · exact fun h=>hqr (Subtype.ext (hdisjoint q (hT q) r (hT r) (hne q) (hne r) h))
 let f:R ⧸ L →ₗ[k] ∀q:T,R ⧸ J' q:=
  LinearMap.pi fun q=>(Ideal.Quotient.factorₐ k (hle q)).toLinearMap
 have hsurj:Function.Surjective f:=by
  intro x
  obtain⟨y,hy⟩:=Ideal.quotientInfToPiQuotient_surj hcop x
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective y
  refine⟨Ideal.Quotient.mk L a, ?_⟩
  funext q
  exact congrFun hy q
 have hd:=LinearMap.finrank_le_finrank_of_surjective hsurj
 rw[Module.finrank_pi_fintype] at hd
 change (∑q:T,Module.finrank k (R ⧸ J q))≤_ at hd
 rw[Finset.sum_coe_sort T (fun q=>Module.finrank k (R ⧸ J q))] at hd
 change (∑q∈qs.filter (fun q=>J q≠ ⊤),Module.finrank k (R ⧸ J q))≤_ at hd
 rw[Finset.sum_filter] at hd
 convert hd using 1
 symm
 apply Finset.sum_congr rfl
 intro q _
 by_cases h:J q= ⊤
 · let:Subsingleton (R ⧸ J q):=Ideal.Quotient.subsingleton_iff.mpr h
   have hzero:Module.finrank k (R ⧸ J q)=0:=Module.finrank_eq_zero_of_subsingleton k _
   simp only[hzero,ite_self]
 · simp[h]
abbrev lNG(s:Slice) (I:Ideal dJB):=
 Plane (dHM s) ⧸ I.map (fB1 s)
abbrev lNF(s:Slice) (I:Ideal dJB):=
 Module.Finite (dHM s) (lNG s I)
def lN8(s:Slice)(I:Ideal dJB):ℕ:=
 Module.finrank (dHM s) (lNG s I)
theorem lPh(s:Slice)(P Q:Jet)(S:Finset (Ideal dJB))
  (hS:lNH P Q S)(ht:lNV s)(n:ℕ)
  (hB:lNE (lPp s P) (lPp s Q) n):
  (∀I∈S,lNF s I)∧(∑I∈S,lN8 s I)≤n:=by
 let L:=Ideal.span ({lPp s P,lPp s Q}:Set (Plane (dHM s)))
 let J (I:Ideal dJB):=I.map (fB1 s)
 let:Module.Finite (dHM s) (Plane (dHM s) ⧸ L):=hB.1
 have hcont (I:Ideal dJB) (hi:I∈S):L≤J I:=by
  change Ideal.span ({lPp s P,lPp s Q}:Set (Plane (dHM s)))≤J I
  rw[Ideal.span_insert,sup_le_iff]
  exact⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.1),
   (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.2)⟩
 refine⟨fun I hi=>Module.Finite.of_surjective
  (Ideal.Quotient.factorₐ (dHM s) (hcont I hi)).toLinearMap
  (Ideal.Quotient.factor_surjective (hcont I hi)), ?_⟩
 refine(lPQ L J S hcont (fun I hi=>(ht I (hS I hi).1).imp_right And.left) ?_)
  |>.trans hB.2
 intro I hi I' hi' hn hn' heq
 rw[←((ht I (hS I hi).1).resolve_left hn).2,
  ←((ht I' (hS I' hi').1).resolve_left hn').2,show I.map (fB1 s)=I'.map (fB1 s) from heq]
end
end
end lNO
end
section
namespace lNO
noncomputable section
open K1 a6C dHs
theorem lPE:fB1 .seed=lFP:=rfl
theorem lOJ:fB1 .jets=lFO:=rfl
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev lNJ:=MvPolynomial (Fin 2) Seeds
private def aeX(e:Fin 4 ≃ Fin 2 ⊕ Fin 2):dJB ≃+* lNJ:=
 ((MvPolynomial.renameEquiv FX e).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem lN4(e:Fin 4 ≃ Fin 2 ⊕ Fin 2):
  (algebraMap lNJ lEH).comp (aeX e).toRingHom =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
    (Sum.elim MvPolynomial.X (fun i=>MvPolynomial.C (dIt i)) ∘ e):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[aeX]
   rfl
 · intro i
   rw[RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Function.comp_apply]
   change algebraMap lNJ lEH
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
     (MvPolynomial.renameEquiv FX e (MvPolynomial.X i)))=_
   rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,MvPolynomial.algebraMap_def]
   cases e i<;>simp[dIt]
private theorem lO3(e:Fin 4 ≃ Fin 2 ⊕ Fin 2)
  (I:Ideal dJB)(hI:I.IsPrime):
  let f:=(algebraMap lNJ lEH).comp (aeX e).toRingHom
  I.map f= ⊤ ∨ (I.map f).IsPrime∧(I.map f).comap f=I:=by
 dsimp only
 let S:Submonoid lNJ:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let J:=I.map (aeX e).toRingHom
 rw[←Ideal.map_map]
 by_cases ht:J.map (algebraMap lNJ lEH)= ⊤
 · exact Or.inl ht
 have hJ:J.IsPrime:=by
  change (I.map (aeX e:dJB →+* lNJ)).IsPrime
  rw[Ideal.map_comap_of_equiv (aeX e)]
  exact hI.comap _
 have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint S lEH J).mp ht
 refine Or.inr ⟨IsLocalization.isPrime_of_isPrime_disjoint S lEH J hJ hd, ?_⟩
 rw[←Ideal.comap_comap]
 have hcontract:(J.map (algebraMap lNJ lEH)).comap (algebraMap lNJ lEH)=J:=
  IsLocalization.under_map_of_isPrime_disjoint S lEH hJ hd
 change ((J.map (algebraMap lNJ lEH)).comap (algebraMap lNJ lEH)).comap
  (aeX e).toRingHom=I
 rw[hcontract]
 exact Ideal.comap_map_of_bijective _ (aeX e).bijective
theorem lPG:lNV .seed:=by
 intro I hI
 rw[lPE]
 let e:Fin 4 ≃ Fin 2 ⊕ Fin 2:=(finSumFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
 have h:(algebraMap lNJ lEH).comp (aeX e).toRingHom=lFP:=by
  rw[lN4]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[lFP]
  · intro i
    simp only[lFP,MvPolynomial.eval₂Hom_X',Function.comp_apply]
    fin_cases i<;>rfl
 exact h ▸ lO3 e I hI
theorem lOL:lNV .jets:=by
 intro I hI
 rw[lOJ]
 let e:Fin 4 ≃ Fin 2 ⊕ Fin 2:=(finSumFinEquiv (m:=2) (n:=2)).symm
 have h:(algebraMap lNJ lEH).comp (aeX e).toRingHom=lFO:=by
  rw[lN4]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[lFO]
  · intro i
    simp only[lFO,MvPolynomial.eval₂Hom_X',Function.comp_apply]
    fin_cases i<;>rfl
 exact h ▸ lO3 e I hI
end
end lNO
end
section
set_option maxHeartbeats 1000000
namespace lNO
noncomputable section
open a6C dHs lEQ lNL
open lER (Slice)
open scoped BigOperators
def c1:Prop:=lNV .ordinate∧lNV .mixed
def c2:Prop:=
 ∀(F:Type) [Field F] (P Q:Plane F) (b j c k:ℕ),
  j≤b→k≤c→lNU P Q →
  P.totalDegree≤b→ P.degreeOf 1≤j→Q.totalDegree≤c→Q.degreeOf 1≤k →
  lNE P Q (b*k+c*j-j*k)
def c3:Prop:=
 ∀(F:Type) [Field F] (P Q:Plane F) (u j v k:ℕ),
  lNU P Q →
  P.degreeOf 0≤u→ P.degreeOf 1≤j→Q.degreeOf 0≤v→Q.degreeOf 1≤k →
  lNE P Q (u*k+v*j)
private theorem lPl{F:Type} [CommRing F]
  (I:Ideal (MvPolynomial (Fin 4) F))(J:Ideal (MvPolynomial (Fin 2) F))
  (e:(MvPolynomial (Fin 4) F ⧸ I) ≃ₐ[F] (MvPolynomial (Fin 2) F ⧸ J)):
  (Module.Finite F (MvPolynomial (Fin 2) F ⧸ J) →
   Module.Finite F (MvPolynomial (Fin 4) F ⧸ I)) ∧
  Module.finrank F (MvPolynomial (Fin 4) F ⧸ I) =
   Module.finrank F (MvPolynomial (Fin 2) F ⧸ J):=by
 refine⟨?_,e.toLinearEquiv.finrank_eq⟩
 intro h
 let:Module.Finite F (MvPolynomial (Fin 2) F ⧸ J):=h
 exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
private theorem lPF(I:Ideal dJB):
  Module.finrank SeedField (lE1 I)=lN8 .seed I:=rfl
private theorem lPg(I:Ideal dJB):
  Module.finrank lE7 (lE0 I)=lN8 .ordinate I:=by
 have h:=(lPl (F:=lE7) _ _ (lPc I)).2
 exact h
private theorem lO8(I:Ideal dJB):
  Module.finrank lE7 (lEZ I)=lN8 .mixed I:=by
 have h:=(lPl (F:=lE7) _ _ (lO6 I)).2
 exact h
private theorem lOK(I:Ideal dJB):
  Module.finrank SeedField (lEY I)=lN8 .jets I:=rfl
private theorem lFY(I:Ideal dJB)(h:lNF .ordinate I):
  Module.Finite lE7 (lE0 I):=by
 have hf:=(lPl (F:=lE7) _ _ (lPc I)).1
 exact hf h
private theorem lFR(I:Ideal dJB)(h:lNF .mixed I):
  Module.Finite lE7 (lEZ I):=by
 have hf:=(lPl (F:=lE7) _ _ (lO6 I)).1
 exact hf h
theorem dIQ(h1:c1)(h2:c2)(h3:c3):lNL.c4:=by
 intro P Q hp s t hs ht hP hQ S hS
 have hcap (k:Slice) (R:Jet) (d:Shape) (hR:lE5 R d):=lPq k R d hR
 have hseed:=lPh .seed P Q S hS lPG _
  (h2 (dHM .seed) _ _ s.B s.J t.B t.J hs ht (lPr .seed lPG P Q hp)
   (hcap .seed P s hP).1 (hcap .seed P s hP).2
   (hcap .seed Q t hQ).1 (hcap .seed Q t hQ).2)
 have hord:=lPh .ordinate P Q S hS h1.1 _
  (h3 (dHM .ordinate) _ _ s.U s.J t.U t.J (lPr .ordinate h1.1 P Q hp)
   (hcap .ordinate P s hP).1 (hcap .ordinate P s hP).2
   (hcap .ordinate Q t hQ).1 (hcap .ordinate Q t hQ).2)
 have hmix:=lPh .mixed P Q S hS h1.2 _
  (h3 (dHM .mixed) _ _ s.U s.B t.U t.B (lPr .mixed h1.2 P Q hp)
   (hcap .mixed P s hP).1 (hcap .mixed P s hP).2
   (hcap .mixed Q t hQ).1 (hcap .mixed Q t hQ).2)
 have hjcap (R:Jet) (d:Shape) (hR:lE5 R d):
   (lPp .jets R).totalDegree≤d.U:=hcap .jets R d hR
 have hj:lNE (lPp .jets P) (lPp .jets Q) (s.U*t.U):=by
  have h:=h2 (dHM .jets) _ _ s.U s.U t.U t.U le_rfl le_rfl (lPr .jets lOL P Q hp)
   (hjcap P s hP) ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hjcap P s hP))
   (hjcap Q t hQ) ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hjcap Q t hQ))
  rw[Nat.mul_comm t.U s.U,Nat.add_sub_cancel] at h
  exact h
 have hjets:=lPh .jets P Q S hS lOL _ hj
 constructor
 · intro I hI
   exact⟨hseed.1 I hI,lFY I (hord.1 I hI),lFR I (hmix.1 I hI),
    hjets.1 I hI⟩
 intro i
 fin_cases i
 · change (∑I∈S,Module.finrank SeedField (lE1 I))≤ s.B*t.J+t.B*s.J-s.J*t.J
   simpa only[lPF] using hseed.2
 · change (∑I∈S,Module.finrank lE7 (lE0 I))≤ s.U*t.J+t.U*s.J
   simpa only[lPg] using hord.2
 · change (∑I∈S,Module.finrank lE7 (lEZ I))≤ s.U*t.B+t.U*s.B
   simpa only[lO8] using hmix.2
 · change (∑I∈S,Module.finrank SeedField (lEY I))≤ s.U*t.U
   simpa only[lOK] using hjets.2
end
end lNO
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace lNP
noncomputable section
open a6C dHs lEQ lNO MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev Indices:=Fin 2 ⊕ Fin 4
private abbrev kub:=MvPolynomial (Fin 4) FX
private abbrev Extended:=MvPolynomial (Fin 2) dJB
private abbrev Flat:=MvPolynomial Indices FX
private abbrev Target:=Plane lE7
private abbrev nest:Flat ≃ₐ[FX] Extended:=sumAlgEquiv FX (Fin 2) (Fin 4)
private def aef(op:Flat→Flat→Flat)(a b:FX):Fin 4→Flat:=
 ![op (MvPolynomial.X (.inr 0)) (C a*MvPolynomial.X (.inl 0)*MvPolynomial.X (.inr 1)),
  MvPolynomial.X (.inr 1),
  op (MvPolynomial.X (.inr 2)) (C b*MvPolynomial.X (.inl 1)*MvPolynomial.X (.inr 3)),
  MvPolynomial.X (.inr 3)]
private def lPH(op:Flat→Flat→Flat)(a b:FX):Flat →ₐ[FX] Flat:=
 aeval (Sum.elim (fun i=>MvPolynomial.X (.inl i)) (aef op a b))
private def aI5(a b:FX):Flat ≃ₐ[FX] Flat:=by
 refine AlgEquiv.ofAlgHom (lPH (· - ·) a b) (lPH (· + ·) a b) ?_ ?_
 · apply algHom_ext
   rintro (i | i)
   · simp[lPH]
   · fin_cases i<;>simp[lPH,aef,algebraMap_eq]
 · apply algHom_ext
   rintro (i | i)
   · simp[lPH]
   · fin_cases i<;>simp[lPH,aef,algebraMap_eq]
private def indices:Indices ≃ Indices where
 toFun:=Sum.elim ![Sum.inr 0,Sum.inr 1] ![Sum.inr 2,Sum.inl 0,Sum.inr 3,Sum.inl 1]
 invFun:=Sum.elim ![Sum.inr 1,Sum.inr 3] ![Sum.inl 0,Sum.inl 1,Sum.inr 0,Sum.inr 2]
 left_inv:=by rintro (i | i)<;>fin_cases i<;>rfl
 right_inv:=by rintro (i | i)<;>fin_cases i<;>rfl
private def dHe:Flat ≃ₐ[FX] Extended:=
 (renameEquiv FX indices).trans nest
private def aeX(b:FX):Extended ≃+* Extended:=
 ((nest.symm.trans (aI5 1 b)).trans dHe).toRingEquiv
private def finish:Flat →+* Target:=
 (algebraMap Extended Target).comp dHe.toRingEquiv.toRingHom
private theorem lOw(i:Indices):
  finish (MvPolynomial.X i)=Sum.elim MvPolynomial.X (fun j=>C (lGe j)) (indices i):=by
 change algebraMap Extended Target (nest (renameEquiv FX indices (MvPolynomial.X i)))=_
 rw[renameEquiv_apply,rename_X,MvPolynomial.algebraMap_def]
 cases indices i<;>simp[lGe]
private theorem lOv(c:FX):finish (C c)=C (algebraMap FX lE7 c):=by
 change algebraMap Extended Target (nest (renameEquiv FX indices (C c)))=_
 rw[renameEquiv_apply,rename_C,sumAlgEquiv_C_inl,MvPolynomial.algebraMap_def,map_C]
 rfl
private def lineMap(b:FX):dJB →+* Target:=
 ((algebraMap Extended Target).comp (aeX b).toRingHom).comp C
private theorem lO0(b:FX):
  lineMap b=eval₂Hom (C.comp (algebraMap FX lE7))
   (![C (lGe 2)-C (lGe 0)*MvPolynomial.X 0,MvPolynomial.X 0,
     C (lGe 3)-C (algebraMap FX lE7 b)*C (lGe 1)*MvPolynomial.X 1,
     MvPolynomial.X 1]:Fin 4→Target):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change finish (aI5 1 b (nest.symm (C (C c))))=_
   rw[sumAlgEquiv_symm_C_C]
   change finish (lPH (· - ·) 1 b (C c))=_
   rw[show lPH (· - ·) 1 b (C c)=C c by simp[algebraMap_eq]]
   rw[lOv,eval₂Hom_C,RingHom.comp_apply]
 · intro i
   change finish (aI5 1 b (nest.symm (C (MvPolynomial.X i))))=_
   rw[sumAlgEquiv_symm_C_X]
   change finish (lPH (· - ·) 1 b (MvPolynomial.X (.inr i)))=_
   rw[lPH,aeval_X,Sum.elim_inr,eval₂Hom_X']
   fin_cases i<;>simp[aef,lOw,lOv,indices]
private theorem lPe:lineMap 0=fB1 .ordinate:=by
 change lineMap 0=eval₂Hom (C.comp (algebraMap FX lE7))
  (lN9 .ordinate:Fin 4→Target)
 rw[lO0]
 apply congrArg (eval₂Hom (C.comp (algebraMap FX lE7)))
 funext i
 fin_cases i<;>simp[lN9,lPt,lPb,lOi]<;>rfl
private theorem lO7:lineMap 1=fB1 .mixed:=by
 change lineMap 1=eval₂Hom (C.comp (algebraMap FX lE7))
  (lN9 .mixed:Fin 4→Target)
 rw[lO0]
 apply congrArg (eval₂Hom (C.comp (algebraMap FX lE7)))
 funext i
 fin_cases i<;>simp[lN9,lPt,lPb,lOi]
private theorem lPi{R σ:Type} [CommRing R](I:Ideal R)(hI:I.IsPrime):
  (I.map (C:R →+* MvPolynomial σ R)).IsPrime:=by
 let:I.IsPrime:=hI
 let q:MvPolynomial σ R →+* MvPolynomial σ (R ⧸ I):=
  MvPolynomial.map (Ideal.Quotient.mk I)
 have hq:RingHom.ker q=I.map C:=by
  dsimp only[q]
  rw[MvPolynomial.ker_map,Ideal.mk_ker]
 rw[←hq]
 exact RingHom.ker_isPrime q
private theorem lO2(b:FX)(I:Ideal dJB)(hI:I.IsPrime):
  I.map (lineMap b)= ⊤ ∨
   (I.map (lineMap b)).IsPrime∧(I.map (lineMap b)).comap (lineMap b)=I:=by
 let C₀:dJB →+* Extended:=C
 let e:=aeX b
 let L:=algebraMap Extended Target
 let E:=I.map C₀
 let J:=E.map e.toRingHom
 let S:Submonoid Extended:=(nonZeroDivisors kub).map C
 have hE:E.IsPrime:=lPi I hI
 have hEback:E.comap C₀=I:=by
  ext p
  constructor
  · intro hp
    change C p∈I.map C₀ at hp
    simpa using (MvPolynomial.mem_map_C_iff.mp hp 0)
  · exact Ideal.mem_map_of_mem C₀
 have hJ:J.IsPrime:=by
  change (E.map (e:Extended →+* Extended)).IsPrime
  rw[Ideal.map_comap_of_equiv e]
  exact hE.comap _
 have hmap:I.map (lineMap b)=J.map L:=by
  change I.map ((L.comp e.toRingHom).comp C₀)=_
  rw[←Ideal.map_map, ←Ideal.map_map]
 rw[hmap]
 by_cases ht:J.map L= ⊤
 · exact Or.inl ht
 have hd:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint S Target J).mp ht
 refine Or.inr ⟨IsLocalization.isPrime_of_isPrime_disjoint S Target J hJ hd, ?_⟩
 have hback:(J.map L).comap L=J:=
  IsLocalization.under_map_of_isPrime_disjoint S Target hJ hd
 change (J.map L).comap ((L.comp e.toRingHom).comp C₀)=I
 rw[←Ideal.comap_comap, ←Ideal.comap_comap,hback]
 have heback:J.comap e.toRingHom=E:=Ideal.comap_map_of_bijective _ e.bijective
 rw[heback,hEback]
theorem proof:lNO.c1:=by
 constructor
 · intro I hI
   rw[←lPe]
   exact lO2 0 I hI
 · intro I hI
   rw[←lO7]
   exact lO2 1 I hI
end
end lNP
end
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace lNN
noncomputable section
open a6C dHs lES
open scoped BigOperators
private def lOM(F:Type*)[CommRing F](n:ℕ):
  Polynomial (MvPolynomial (Fin n) F) ≃+* MvPolynomial (Fin (n+1)) F:=
 (MvPolynomial.optionEquivLeft F (Fin n)).symm.toRingEquiv.trans
  (MvPolynomial.renameEquiv F (finSuccEquivLast (n:=n)).symm).toRingEquiv
private theorem lOO(F:Type*)[CommRing F](n:ℕ):
  lOM F n Polynomial.X=MvPolynomial.X (Fin.last n):=by
 change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft F (Fin n)).symm Polynomial.X)=_
 simp
private theorem lON(F:Type*)[CommRing F](n:ℕ)
  (a:MvPolynomial (Fin n) F):
  lOM F n (Polynomial.C a)=MvPolynomial.rename Fin.castSucc a:=by
 have h:(MvPolynomial.optionEquivLeft F (Fin n)).symm (Polynomial.C a) =
   MvPolynomial.rename some a:=by
  change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none))
   (Polynomial.C a)=_
  simp
 change MvPolynomial.rename _
  ((MvPolynomial.optionEquivLeft F (Fin n)).symm (Polynomial.C a))=_
 have he:(finSuccEquivLast (n:=n)).symm ∘ some=Fin.castSucc:=by
  funext i
  simp
 rw[h,MvPolynomial.rename_rename,he]
private theorem castLE_succ(n:ℕ):
  (Fin.castLE (Nat.le_succ n):Fin n→Fin (n+1))=Fin.castSucc:=by
 funext i
 apply Fin.ext
 rfl
def lOF:Jet ≃+* dJB:=
 (Polynomial.mapEquiv (lOM FX 2)).trans (lOM FX 3)
theorem lOG(P:Jet):lOF P=toJet P:=by
 have hroot:(lOM FX 2).toRingHom=toRoot:=by
  apply Polynomial.ringHom_ext
  · intro a
    simpa[toRoot,dLl,castLE_succ] using lON FX 2 a
  · simpa[toRoot,Polynomial.coe_eval₂RingHom] using lOO FX 2
 have hjet:lOF.toRingHom=toJet:=by
  apply Polynomial.ringHom_ext
  · intro a
    change lOM FX 3 ((Polynomial.C a).map (lOM FX 2).toRingHom) =
     toJet (Polynomial.C a)
    rw[Polynomial.map_C,lON,hroot]
    simp[toJet,dLk,castLE_succ]
  · change lOM FX 3 (Polynomial.X.map (lOM FX 2).toRingHom) =
     toJet Polynomial.X
    rw[Polynomial.map_X,lOO]
    simp[toJet]
 exact RingHom.congr_fun hjet P
private theorem lO5(F:Type*)[Field F](n:ℕ)
  (m:Ideal (MvPolynomial (Fin n) F)) [m.IsMaximal]:m.height=n:=by
 induction n with
 | zero=>
  have hd:ringKrullDim (MvPolynomial (Fin 0) F)=0:=by
   rw[ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv F (Fin 0)),
    ringKrullDim_eq_zero_of_field]
  have h:=Ideal.height_le_ringKrullDim_of_isPrime (I:=m)
  rw[hd] at h
  exact le_antisymm (by exact_mod_cast h) (by simp)
 | succ n ih=>
  let e:=(MvPolynomial.finSuccEquiv F n).toRingEquiv
  let M:=m.map e
  have:M.IsMaximal:=Ideal.map_isMaximal_of_equiv e
  let p:=M.comap (Polynomial.C:MvPolynomial (Fin n) F →+* _)
  have:p.IsMaximal:=
   Polynomial.isMaximal_comap_C_of_isJacobsonRing M
  have:M.LiesOver p:=⟨rfl⟩
  rw[←e.height_map m,Polynomial.height_eq_height_add_one p M,ih p]
  simp
private theorem lOB{R:Type*} [CommRing R][IsNoetherianRing R]
  [IsJacobsonRing R]{J I:Ideal R}(hI:I∈J.minimalPrimes):
  ∃m:Ideal R,m.IsMaximal∧I≤ m ∧
   ∀q∈J.minimalPrimes,q≤ m→ q=I:=by
 classical
 let fmin:=J.finite_minimalPrimes_of_isNoetherianRing
 let s:=fmin.toFinset.erase I
 have hs (q:s):∃x:R,x∈q.val∧x∉I:=by
  obtain⟨hne,hq⟩:=Finset.mem_erase.mp q.property
  have hmin:q.val∈J.minimalPrimes:=fmin.mem_toFinset.mp hq
  by_contra! h
  exact hne (le_antisymm h (hI.2 hmin.1 h))
 choose f hf hfi using hs
 let x:R:= ∏q:s,f q
 have:I.IsPrime:=hI.isPrime
 have hxI:x∉I:=by
  intro hx
  obtain⟨q,_,hq⟩:=Ideal.IsPrime.prod_mem_iff.mp hx
  exact hfi q hq
 have hrad:I.jacobson=I:=(isJacobsonRing_iff_prime_eq.mp inferInstance) _ hI.isPrime
 have hm:∃m:Ideal R,m.IsMaximal∧I≤ m∧x∉m:=by
  by_contra! h
  apply hxI
  rw[←hrad,Ideal.jacobson,Ideal.mem_sInf]
  intro m hm
  exact h m hm.2 hm.1
 obtain⟨m,hm,hIm,hxm⟩:=hm
 refine⟨m,hm,hIm,fun q hq hqm=> ?_⟩
 by_contra hne
 let i:s:=⟨q,Finset.mem_erase.mpr ⟨hne,fmin.mem_toFinset.mpr hq⟩⟩
 exact hxm (hqm (q.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) (hf i)))
private theorem lPj{a b:dJB}{I:Ideal dJB}
  (hI:I∈(Ideal.span {a,b}).minimalPrimes):
  2≤ringKrullDim (CoordinateRing I):=by
 classical
 let J:Ideal dJB:=Ideal.span {a,b}
 obtain⟨m,hm,hIm,honly⟩:=lOB hI
 have:m.IsPrime:=hm.isPrime
 have hJm:J≤ m:=hI.le.trans hIm
 let M:Ideal (dJB ⧸ J):=m.map (Ideal.Quotient.mk J)
 let m':PrimeSpectrum (dJB ⧸ J):=
  ⟨M,Ideal.isPrime_map_quotientMk_of_isPrime hJm⟩
 have henc:({a,b}:Set dJB).encard≤2:=by
  simpa[one_add_one_eq_two] using Set.encard_insert_le ({b}:Set dJB) a
 have hmheight:m.height=(4:ℕ∞):=by
  simpa only[Nat.cast_ofNat] using lO5 FX 4 m
 have hquot:(4:ℕ∞)≤Ideal.height (R:=dJB ⧸ J) M+2:=by
  rw[←hmheight]
  exact(Ideal.height_le_height_add_encard_of_subset {a,b}
   (show({a,b}:Set dJB)⊆m from Ideal.span_le.mp hJm)).trans
    (add_le_add le_rfl henc)
 have htall:1<Order.height m':=by
  rw[←PrimeSpectrum.height_eq_orderHeight (R:=dJB ⧸ J) m']
  by_contra! h
  have hbad:(4:ℕ∞)≤1+2:=hquot.trans (add_le_add h le_rfl)
  exact(by decide:¬ (4:ℕ∞)≤1+2) hbad
 obtain⟨q,p,hpq,hqm⟩:=Order.one_lt_height_iff.mp htall
 let e:=J.primeSpectrumQuotientOrderIsoZeroLocus
 have hm':(e m').val.asIdeal=m:=by
  change (m.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)=m
  rw[Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
   ←RingHom.ker_eq_comap_bot,J.mk_ker,
   sup_eq_left.mpr hJm]
 have habove (r:PrimeSpectrum (dJB ⧸ J)) (hr:r≤ m'):
   I≤(e r).val.asIdeal:=by
  have hrm:(e r).val.asIdeal≤ m:=hm' ▸ e.monotone hr
  have:(e r).val.asIdeal.IsPrime:=(e r).val.isPrime
  obtain⟨u,hu,hule⟩:=Ideal.exists_minimalPrimes_le
   (show J≤(e r).val.asIdeal from (e r).property)
  exact honly u hu (hule.trans hrm) ▸ hule
 let liftPrime (r:PrimeSpectrum (dJB ⧸ J)) (hr:r≤ m'):
   PrimeSpectrum (CoordinateRing I):=
  I.primeSpectrumQuotientOrderIsoZeroLocus.symm ⟨(e r).val,habove r hr⟩
 have hmono {r t:PrimeSpectrum (dJB ⧸ J)} {hr:r≤ m'} {ht:t≤ m'}
   (hlt:r<t):liftPrime r hr<liftPrime t ht:=
  I.primeSpectrumQuotientOrderIsoZeroLocus.symm.strictMono (e.strictMono hlt)
 let p₀:=liftPrime p (hpq.trans hqm).le
 let p₁:=liftPrime q hqm.le
 let p₂:=liftPrime m' le_rfl
 have h₀₁:p₀<p₁:=hmono (hr:=(hpq.trans hqm).le) (ht:=hqm.le) hpq
 have h₁₂:p₁<p₂:=hmono (hr:=hqm.le) (ht:=le_rfl) hqm
 have htall':1<Order.height p₂:=
  Order.one_lt_height_iff.mpr ⟨p₁,p₀,h₀₁,h₁₂⟩
 have htwo:(2:ℕ∞)≤Order.height p₂:=by
  simpa only[one_add_one_eq_two] using (ENat.add_one_le_iff ENat.one_ne_top).mpr htall'
 exact(WithBot.coe_le_coe.mpr htwo).trans (Order.height_le_krullDim p₂)
private theorem lPk{a b:dJB}(ha:a≠0)
  (hcop:∀D:dJB,Irreducible D→D∣a→ ¬ D∣b)
  {I:Ideal dJB} [I.IsPrime](haI:a∈I)(hbI:b∈I):
  ringKrullDim (CoordinateRing I)≤2:=by
 have hI₀:I≠ ⊥ := fun h=>ha (by simpa[h] using haI)
 obtain⟨D,hD,hprime⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹I.IsPrime› hI₀
 let T:Ideal dJB:=Ideal.span {D}
 have:T.IsPrime:=(Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
 have hT₀:(⊥ : Ideal dJB)<T:=
  bot_lt_iff_ne_bot.mpr (fun h=>hprime.ne_zero (Ideal.span_singleton_eq_bot.mp h))
 have hTI:T<I:=by
  refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr hD) ?_
  intro he
  exact hcop D hprime.irreducible
   (Ideal.mem_span_singleton.mp (he ▸ haI:a∈T))
   (Ideal.mem_span_singleton.mp (he ▸ hbI:b∈T))
 have hd:ringKrullDim dJB=4:=by simp[dJB,ringKrullDim_eq_zero_of_field]
 have hbound:ringKrullDim (CoordinateRing I)+2≤4:=by
  calc
   _=(ringKrullDim (CoordinateRing I)+1)+1:=by rw[add_assoc];norm_num
   _≤ringKrullDim (CoordinateRing T)+1:=
    add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hTI) le_rfl
   _≤ringKrullDim (dJB ⧸ (⊥ : Ideal dJB)):=
    Ideal.ringKrullDim_quotient_succ_le_of_lt hT₀
   _=4:=(RingEquiv.quotientBot dJB).ringKrullDim.trans hd
 exact(ENat.WithBot.add_le_add_natCast_right_iff (c:=2)).mp
  (by simpa only[Nat.cast_ofNat,show(2:WithBot ℕ∞)+2=4 by decide] using hbound)
theorem proof:lNL.c3:=by
 classical
 intro P Q h
 let a:=toJet P
 let b:=toJet Q
 have ha:a≠0:=by
  rw[show a=lOF P from (lOG P).symm]
  exact map_ne_zero_iff lOF lOF.injective |>.mpr h.left_ne
 have hcop (D:dJB) (hD:Irreducible D) (hDa:D∣a):¬ D∣b:=by
  obtain⟨d,rfl⟩:=lOF.surjective D
  rw[show a=lOF P from (lOG P).symm,map_dvd_iff] at hDa
  rw[show b=lOF Q from (lOG Q).symm,map_dvd_iff]
  exact h.lFT d ((MulEquiv.irreducible_iff lOF).mp hD) hDa
 let J:Ideal dJB:=Ideal.span {a,b}
 let fmin:=J.finite_minimalPrimes_of_isNoetherianRing
 let S:=fmin.toFinset
 refine⟨S, ?_, ?_⟩
 · intro I hI
   have hmin:I∈J.minimalPrimes:=fmin.mem_toFinset.mp hI
   have:I.IsPrime:=hmin.isPrime
   have haI:a∈I:=hmin.le (Ideal.subset_span (by simp))
   have hbI:b∈I:=hmin.le (Ideal.subset_span (by simp))
   exact⟨hmin.isPrime,le_antisymm (lPk ha hcop haI hbI)
    (lPj hmin),haI,hbI⟩
 · intro z R hP hQ
   let e:=lFC z R
   have:(RingHom.ker e).IsPrime:=RingHom.ker_isPrime e
   have hJ:J≤RingHom.ker e:=by
    refine Ideal.span_le.mpr ?_
    intro g hg
    simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact(lFp z R P).trans hP
    · exact(lFp z R Q).trans hQ
   obtain⟨I,hI,hIe⟩:=Ideal.exists_minimalPrimes_le hJ
   exact⟨I,fmin.mem_toFinset.mpr hI,hIe⟩
end
end lNN
end
section
set_option maxSynthPendingDepth 8
namespace lNM
noncomputable section
section
open a6C lEQ lES Polynomial
private def lOH:Jet →+* MvPolynomial (Fin 2) Seeds:=
 (MvPolynomial.finSuccEquiv Seeds 1).symm.toRingHom.comp
  (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.toRingHom)
private theorem lN6(P:Jet)(d:Fin 2 →₀ ℕ):
  (lOH P).coeff d=(P.coeff (d 0)).coeff (d 1):=by
 let Q:=P.map (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.toRingHom
 change ((MvPolynomial.finSuccEquiv Seeds 1).symm Q).coeff d=_
 rw[←Finsupp.cons_tail d, ←MvPolynomial.finSuccEquiv_coeff_coeff,
  AlgEquiv.apply_symm_apply]
 simp only[Q,Polynomial.coeff_map]
 change ((MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm (P.coeff (d 0))).coeff d.tail=_
 rw[MvPolynomial.coeff_uniqueAlgEquiv_symm]
 rfl
private theorem lOI:Function.Injective lOH:=
 (MvPolynomial.finSuccEquiv Seeds 1).symm.injective.comp
  (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.injective)
def lPA:Jet →+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) FX):=
 (MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2)).toRingHom.comp lOH
theorem lN7(P:Jet)(e d:Fin 2 →₀ ℕ):
  ((lPA P).coeff e).coeff d=((P.coeff (d 0)).coeff (d 1)).coeff e:=by
 rw[←lN6]
 change ((MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2) (lOH P)).coeff e).coeff d =
  ((lOH P).coeff d).coeff e
 simp[MvPolynomial.commAlgEquiv,AddMonoidAlgebra.commAlgEquiv,
  AddMonoidAlgebra.curryAlgEquiv,AddMonoidAlgebra.curryRingEquiv,
  AddMonoidAlgebra.curryAddEquiv,AddMonoidAlgebra.coeff_domCongr]
theorem lPB:Function.Injective lPA:=
 (MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2)).injective.comp lOI
def jetDegree(P:Jet):ℕ:=(lOH P).totalDegree
def a8L(P:Jet):ℕ:=(lPA P).totalDegree
theorem lOD{P Q:Jet}(hP:P≠0)(hQ:Q≠0):
  jetDegree (P*Q)=jetDegree P+jetDegree Q:=by
 unfold jetDegree
 rw[map_mul,MvPolynomial.totalDegree_mul_of_isDomain
  ((map_ne_zero_iff _ lOI).mpr hP)
  ((map_ne_zero_iff _ lOI).mpr hQ)]
theorem lPw{P Q:Jet}(hP:P≠0)(hQ:Q≠0):
  a8L (P*Q)=a8L P+a8L Q:=by
 unfold a8L
 rw[map_mul,MvPolynomial.totalDegree_mul_of_isDomain
  ((map_ne_zero_iff _ lPB).mpr hP)
  ((map_ne_zero_iff _ lPB).mpr hQ)]
private theorem lPP(d:Fin 2 →₀ ℕ):(d.sum fun _ e=>e)=d 1+d 0:=by
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two,Nat.add_comm]
theorem jetDegree_le(P:Jet)(b:ℕ):
  jetDegree P≤b↔ ∀j i,(P.coeff j).coeff i≠0→i+j≤b:=by
 constructor
 · intro h j i hji
   let d:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![j,i]
   have hd:d∈(lOH P).support:=by
    rw[MvPolynomial.mem_support_iff,lN6]
    exact hji
   have hsum:=(MvPolynomial.le_totalDegree hd).trans h
   rw[lPP] at hsum
   exact hsum
 · intro h
   apply Finset.sup_le
   intro d hd
   rw[lPP]
   rw[MvPolynomial.mem_support_iff,lN6] at hd
   exact h _ _ hd
theorem lPv(P:Jet)(u:ℕ):
  a8L P≤u↔ ∀j i,((P.coeff j).coeff i).totalDegree≤u:=by
 constructor
 · intro h j i
   apply Finset.sup_le
   intro e he
   apply(MvPolynomial.le_totalDegree (p:=lPA P) ?_).trans h
   apply MvPolynomial.mem_support_iff.mpr
   intro hz
   let d:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![j,i]
   have hzero:=congrArg (fun a:MvPolynomial (Fin 2) FX=>a.coeff d) hz
   rw[lN7,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hzero
   exact(MvPolynomial.mem_support_iff.mp he) hzero
 · intro h
   apply Finset.sup_le
   intro e he
   obtain⟨d,hd⟩:∃d,((lPA P).coeff e).coeff d≠0:=by
    by_contra! hz
    apply MvPolynomial.mem_support_iff.mp he
    ext d
    rw[hz,AddMonoidAlgebra.coeff_zero]
    rfl
   rw[lN7] at hd
   exact(MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)).trans (h _ _)
theorem lPo(P:Jet)(s:a6C.Shape):
  lE5 P s↔jetDegree P≤ s.B∧P.natDegree≤ s.J∧a8L P≤ s.U:=by
 rw[jetDegree_le,lPv]
 constructor
 · intro h
   refine⟨fun j i hji=>(h j i hji).1,natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
   · intro j hj
     apply Polynomial.ext
     intro i
     rw[coeff_zero]
     by_contra hi
     exact(Nat.not_le_of_lt hj) (h j i hi).2.1
   · intro j i
     by_cases hz:(P.coeff j).coeff i=0
     · simp[hz]
     · exact(h j i hz).2.2
 · rintro ⟨hB,hJ,hU⟩ j i hi
   have hj:P.coeff j≠0:=by intro hz;simp[hz] at hi
   exact⟨hB j i hi,(le_natDegree_of_ne_zero hj).trans hJ,hU j i⟩
theorem lOC(f:Equation):jetDegree (C f)=f.natDegree:=by
 apply le_antisymm
 · apply(jetDegree_le _ _).mpr
   intro j i hi
   cases j with
   | zero=>simpa using le_natDegree_of_ne_zero (by simpa using hi:f.coeff i≠0)
   | succ j=>simp at hi
 · by_cases hf:f=0
   · simp[hf]
   · have hc:((C f:Jet).coeff 0).coeff f.natDegree≠0:=by
      simpa[coeff_natDegree] using leadingCoeff_ne_zero.mpr hf
     simpa using (jetDegree_le _ _).mp le_rfl 0 f.natDegree hc
theorem lPu(f:Equation):a8L (C f)=lFV f:=by
 apply le_antisymm
 · apply(lPv _ _).mpr
   intro j i
   cases j with
   | zero=>
    simp only[coeff_C_zero]
    by_cases hi:f.coeff i=0
    · simp[hi]
    · exact Finset.le_sup (f:=fun y=>(f.coeff y).totalDegree) (mem_support_iff.mpr hi)
   | succ j=>simp
 · apply Finset.sup_le
   intro i _
   simpa using (lPv (C f) _).mp le_rfl 0 i
theorem lPx(a:Seeds):a8L (C (C a))=a.totalDegree:=by
 rw[lPu]
 by_cases ha:a=0
 · simp[ha,lFV]
 · simp[lFV,support_C ha]
end
section
open a6C dHs lEQ lES Polynomial
theorem lOu(P:Jet)(hP:P≠0):
  ∃(a:Seeds) (R:Jet),P=C (C a)*R ∧
   ∀b:Seeds,C (C b)∣R→IsUnit b:=by
 classical
 revert hP
 refine(wellFounded_dvdNotUnit (α:=Jet)).induction
  (C:=fun P=>P≠0→ ∃(a:Seeds)(R:Jet),P=C (C a)*R ∧
   ∀b:Seeds,C (C b)∣R→IsUnit b) P ?_
 intro P ih hP
 by_cases h:∃b:Seeds, ¬ IsUnit b∧C (C b)∣P
 · obtain⟨b,hb,Q,hQ⟩:=h
   have hQ0:Q≠0:=fun hz=>hP (by simpa[hz] using hQ)
   have hlt:DvdNotUnit Q P:=
    ⟨hQ0,C (C b),fun hu=>hb (isUnit_C.mp (isUnit_C.mp hu)),hQ.trans (mul_comm _ _)⟩
   obtain⟨a,R,hR,hstrip⟩:=ih Q hlt hQ0
   exact⟨b*a,R,by rw[C_mul,C_mul,mul_assoc, ←hR, ←hQ],hstrip⟩
 · exact⟨1,P,by simp,fun b hb=>by by_contra hu;exact h ⟨b,hu,hb⟩⟩
theorem lOt(D:Jet)(h:¬ lFd D):∃G:ODE,D=lFw G:=by
 let e:Seeds →+* FX:=MvPolynomial.eval (fun _=>0)
 refine⟨D.map (Polynomial.mapRingHom e), ?_⟩
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 simp only[lFw,lER.lFv,Polynomial.coe_mapRingHom,coeff_map]
 have hzero:((D.coeff j).coeff i).totalDegree=0:=
  Nat.eq_zero_of_not_pos (fun hp=>h ⟨j,i,hp⟩)
 obtain hc:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
 rw[hc]
 simp[e]
end
section
open K1 a6C dHs lEQ lNL lES Polynomial
open scoped BigOperators
theorem lOk{P R:Jet}{s:Shape}(hP:P≠0)
  (h:lE5 P s)(hd:R∣P):lE5 R s:=by
 obtain⟨V,hV⟩:=hd
 have hmul:R*V≠0:=hV ▸ hP
 obtain⟨hb,hj,hu⟩:=(lPo P s).mp h
 rw[hV,lOD (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hb
 rw[hV,natDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hj
 rw[hV,lPw (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hu
 exact(lPo R s).mpr ⟨by omega,by omega,by omega⟩
theorem lPs{P:Jet}{a:Seeds}{s:Shape}
  (hP:P≠0)(h:lE5 P s)(hd:C (C a)∣P):a.totalDegree≤ s.U:=by
 have hu:=((lPo _ _).mp (lOk hP h hd)).2.2
 rwa[lPx] at hu
end
end
end lNM
end
end
section
namespace lNR
noncomputable section
open K1 a6C lER Polynomial
def lN0(g:lEC):Jet:=
 C (lFN (lFf g)) +
  Polynomial.X (R:=Equation)*C (lFN g.derivative)
end
end lNR
end
section
set_option maxSynthPendingDepth 8
section
namespace lNR
noncomputable section
open K1 a6C lER Polynomial
theorem lOx(G:Jet)(hn:¬ dHs.lFd G):
  G∈Set.range lFv:=by
 let ev:=MvPolynomial.eval (fun _:Fin 2=>(0:FX))
 refine⟨G.map (Polynomial.mapRingHom ev), ?_⟩
 ext j y e
 have hd:((G.coeff j).coeff y).totalDegree=0:=
  Nat.eq_zero_of_not_pos fun hp=>hn ⟨j,y,hp⟩
 have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
 have hid:MvPolynomial.C (ev ((G.coeff j).coeff y))=(G.coeff j).coeff y:=by
  conv_lhs=>rw[he]
  simpa[ev] using he.symm
 exact congrArg (fun a:Seeds=>a.coeff e)
  (by simpa only[lFv,Polynomial.coe_mapRingHom,coeff_map] using hid:
    (((lFv (G.map (Polynomial.mapRingHom ev))).coeff j).coeff y) =
     (G.coeff j).coeff y)
end
end lNR
end
section
set_option backward.isDefEq.respectTransparency false
namespace lNR
noncomputable section
open K1 a6C lER Polynomial
open scoped BigOperators
private def lPz(z:K):Fin 2→ L:=
 ![algebraMap K L z,(algebraMap K L z)^p]
private def lPJ(z:K):lED →+* (Polynomial L):=
 MvPolynomial.eval (fun i=>C (lPz z i))
private theorem lPN(z:K)(e:Fin 2 →₀ ℕ)(a:(Polynomial L)):
  lPJ z (MvPolynomial.monomial e a) =
   a*C (e.prod fun i n=>lPz z i^n):=by
 simp[lPJ,MvPolynomial.eval_monomial,Finsupp.prod,map_prod,map_pow]
private theorem lPL(z:K)(c:lED):
  lPJ z (∑e∈c.support,MvPolynomial.monomial e (c.coeff e).derivative) =
   (lPJ z c).derivative:=by
 conv_rhs=>rw[c.as_sum]
 simp only[map_sum,lPN,derivative_mul,derivative_C,
  mul_zero,add_zero]
private theorem lPK(g:lEC)(z:K)(T:(Polynomial L)):
  (g.eval₂ (lPJ z) T).derivative =
   (lFf g).eval₂ (lPJ z) T +
    T.derivative*g.derivative.eval₂ (lPJ z) T:=by
 conv_lhs=>rw[eval₂_eq_sum]
 rw[lFf,derivative_apply g]
 simp only[eval₂_sum,eval₂_monomial,eval₂_mul,eval₂_C,eval₂_X_pow,
  map_mul,map_natCast,lPL]
 simp only[Polynomial.sum,derivative_sum,
  derivative_mul,derivative_pow,Finset.sum_add_distrib,Finset.mul_sum]
 apply congrArg (_ + ·)
 apply Finset.sum_congr rfl
 intro j hj
 simp only[eval₂_natCast,map_natCast]
 ring
private theorem lPM(g:lEC)(z:K)(S:(Polynomial K)):
  lFe (lFN g) z S =
   algebraMap (Polynomial L) FX (g.eval₂ (lPJ z) (a7X S)):=by
 unfold lFe lFN atX
 rw[coe_mapRingHom,eval₂_map,hom_eval₂]
 congr 1
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lPJ,lFz]
 · intro i
   fin_cases i<;>simp[lPJ,lFz,lPz,dLt]
theorem lN3{f:Equation}{g:lEC}{a:(Polynomial L)}
  (ha:lEK f g a){z:K}{S:(Polynomial K)}(hzero:lFe f z S=0):
  gbv (lN0 g) z S=0:=by
 have hg:lFe (lFN g) z S=0:=by
  rw[ha.2]
  simpa[lFe,eval₂_mul] using
   mul_eq_zero_of_right ((lFz z) (MvPolynomial.C (algebraMap (Polynomial L) FX a))) hzero
 rw[lPM] at hg
 have ht:g.eval₂ (lPJ z) (a7X S)=0:=
  (IsFractionRing.injective (Polynomial L) FX) (by simpa only[map_zero] using hg)
 have hd:=lPK g z (a7X S)
 rw[ht,derivative_zero] at hd
 have hn:=congrArg (algebraMap (Polynomial L) FX) hd.symm
 rw[map_add,map_mul,map_zero, ←lPM, ←lPM] at hn
 simpa only[lN0,gbv,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
  coe_eval₂RingHom,lFe,atX,a7X,derivative_map] using hn
end
end lNR
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace lNR
noncomputable section
open K1 a6C lER Polynomial
open scoped BigOperators
private def lNX:Equation →+* MvPolynomial (Fin 2) (Polynomial FX):=
 eval₂RingHom (MvPolynomial.map C) (MvPolynomial.C (Polynomial.X (R:=FX)))
private theorem lNY(f:Equation)(e:Fin 2 →₀ ℕ)(y:ℕ):
  ((lNX f).coeff e).coeff y=(f.coeff y).coeff e:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>simp only[map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_add,hf,hg]
 | monomial n c=>
  simp only[lNX,coe_eval₂RingHom,eval₂_monomial, ←map_pow]
  rw[mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,mul_comm,
   C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply,coeff_monomial,Finsupp.single_apply]
  split<;>simp
private theorem lPV(f:Equation)(U:ℕ)
  (hs:∀y,(f.coeff y).totalDegree≤U):(lNX f).totalDegree≤U:=by
 apply Finset.sup_le
 intro e he
 obtain⟨y,hy⟩:∃y,((lNX f).coeff e).coeff y≠0:=by
  by_contra! hz
  exact(MvPolynomial.mem_support_iff.mp he) (Polynomial.ext (by simpa using hz))
 rw[lNY] at hy
 exact(MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hy)).trans (hs y)
private theorem lPC{f A:Equation}(hdiv:f∣A)(hn:A≠0)
  {U:ℕ}(hA:∀y,(A.coeff y).totalDegree≤U)(y:ℕ):
  (f.coeff y).totalDegree≤U:=by
 have hn':lNX A≠0:=by
  intro hz
  apply hn
  ext n e
  simp[←lNY A e n,hz]
 have h:=(MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd lNX hdiv) hn').trans
  (lPV A U hA)
 apply Finset.sup_le
 intro e he
 apply(MvPolynomial.le_totalDegree (p:=lNX f) ?_).trans h
 apply MvPolynomial.mem_support_iff.mpr
 intro hz
 exact(MvPolynomial.mem_support_iff.mp he) (by rw[←lNY,hz,coeff_zero])
private def lOR:lED →+* Seeds:=MvPolynomial.map (algebraMap (Polynomial L) FX)
private theorem lOT:Function.Injective lOR:=
 MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) FX)
private theorem lOS(b:lED):
  (lOR b).totalDegree=b.totalDegree:=by
 unfold lOR MvPolynomial.totalDegree
 rw[MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial L) FX)]
private theorem dSM(g:lEC)(y:ℕ):
  (lFN g).coeff y=lOR (g.coeff y):=coeff_map _ _
private theorem lN5{f:Equation}{g:lEC}{a:(Polynomial L)}
  (ha:lEK f g a)(y:ℕ):
  lOR (g.coeff y)=MvPolynomial.C (algebraMap (Polynomial L) FX a)*f.coeff y:=by
 rw[←dSM,ha.2,coeff_C_mul]
private def lOl(b:lED):lED:=
 ∑e∈b.support,MvPolynomial.monomial e (b.coeff e).derivative
private theorem lOm(b:lED):(lOl b).totalDegree≤b.totalDegree:=
 MvPolynomial.totalDegree_finsetSum_le fun _ he=>
  (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree he)
private theorem lOn(g:lEC)(y:ℕ):
  (lFf g).coeff y=lOl (g.coeff y):=by
 classical
 unfold lFf
 rw[coeff_sum,Polynomial.sum_def,Finset.sum_eq_single y]
 · simp[lOl]
 · intro j _ hj
   exact coeff_monomial_of_ne _ (Ne.symm hj)
 · intro hy
   have hzero:g.coeff y=0:=by simpa[Polynomial.mem_support_iff] using hy
   simp[hzero]
private theorem lOU{f:Equation}{g:lEC}{a:(Polynomial L)}
  (ha:lEK f g a):
  lFN g.derivative=C (MvPolynomial.C (algebraMap (Polynomial L) FX a))*f.derivative:=by
 have hmap:lFN g.derivative=(lFN g).derivative:=
  (derivative_map g lOR).symm
 rw[hmap,ha.2,derivative_mul,derivative_C,zero_mul,zero_add]
private theorem lOh(x:FX)(b:Seeds):
  (MvPolynomial.C x*b).totalDegree≤b.totalDegree:=by
 simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C x) b
theorem lN1{s:Shape}{Q:Jet}(hQ:Q≠0)
  (hc:lE5 Q s)(hj:1≤ s.J){f:Equation}(hf:C f∣Q)
  {g:lEC}{a:(Polynomial L)}(ha:lEK f g a):
  lE5 (lN0 g) s:=by
 have hn:=leadingCoeff_ne_zero.mpr hQ
 have hfQ:f∣Q.leadingCoeff:=(C_dvd_iff_dvd_coeff _ _).mp hf Q.natDegree
 have ht:(Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree≠0:=by
  rw[coeff_natDegree,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn
 have hy:f.natDegree≤ s.B:=(natDegree_le_of_dvd hfQ hn).trans
  ((Nat.le_add_right _ _).trans (hc _ _ ht).1)
 have hu (y:ℕ):(f.coeff y).totalDegree≤ s.U:=by
  apply lPC hfQ hn _ y
  intro j
  by_cases hz:(Q.coeff Q.natDegree).coeff j=0
  · simpa only[←coeff_natDegree,hz,MvPolynomial.totalDegree_zero] using Nat.zero_le s.U
  · exact(hc _ _ hz).2.2
 intro v y hv
 cases v with
 | zero=>
  simp only[lN0,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,
   dSM,lOn] at hv ⊢
  have hfy:f.coeff y≠0:=by
   intro hz
   have hg:g.coeff y=0:=lOT (by simp[lN5 ha y,hz])
   exact hv (by simp[hg,lOl])
  refine⟨(le_natDegree_of_ne_zero hfy).trans hy,Nat.zero_le _, ?_⟩
  rw[lOS]
  refine(lOm _).trans ?_
  rw[←lOS,lN5 ha y]
  exact(lOh _ _).trans (hu y)
 | succ v=>
  simp only[lN0,coeff_add,coeff_C_succ,coeff_X_mul,zero_add] at hv ⊢
  cases v with
  | zero=>
   rw[coeff_C_zero,lOU ha,coeff_C_mul] at hv ⊢
   have hdy:f.derivative.coeff y≠0:=fun hz=>hv (by simp[hz])
   have hdegree:=le_natDegree_of_ne_zero hdy
   have hpos:f.natDegree≠0:=by
    intro hz
    exact hdy (by rw[eq_C_of_natDegree_eq_zero hz,derivative_C,coeff_zero])
   have hlt:=natDegree_derivative_lt hpos
   refine⟨by omega,hj,(lOh _ _).trans ?_⟩
   rw[coeff_derivative]
   have hcast:(↑y+1:Seeds)=MvPolynomial.C (↑y+1:FX):=by simp
   rw[hcast,mul_comm]
   exact(lOh _ _).trans (hu (y+1))
  | succ v=>simp[coeff_C_succ] at hv
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
 Polynomial.isLocalization in
private theorem lOs(f:Equation):∃g a,lEK f g a:=by
 let D:=(nonZeroDivisors ((Polynomial L))).map (MvPolynomial.C:(Polynomial L) →+* lED)
 obtain⟨⟨g,⟨_,d,hd,rfl⟩⟩,he⟩:=IsLocalization.surj (D.map C) f
 obtain⟨a,ha,rfl⟩:=hd
 refine⟨g,a,mem_nonZeroDivisors_iff_ne_zero.mp ha, ?_⟩
 change f*lFN (C (MvPolynomial.C a))=lFN g at he
 simpa[lFN,mul_comm] using he.symm
private theorem lOj{f:Equation}(hd:0<f.natDegree)
  (hp:f.natDegree<p)(hf:f≠0):f.derivative≠0:=by
 let _:CharP FX p:=charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) FX) p
 let _:CharP Seeds p:=charP_of_injective_ringHom (f:=(MvPolynomial.C:FX →+* Seeds))
  (MvPolynomial.C_injective (Fin 2) FX) p
 have hc:(f.natDegree:Seeds)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff Seeds p]
  exact fun h=>(not_le_of_gt hp) (Nat.le_of_dvd hd h)
 intro hzero
 have h:=congrArg (fun A:Equation=>A.coeff (f.natDegree-1)) hzero
 have hs:f.natDegree-1+1=f.natDegree:=by omega
 rw[coeff_zero,coeff_derivative, ←Nat.cast_succ,Nat.succ_eq_add_one,hs,coeff_natDegree] at h
 exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) hc h
theorem lN2{f:Equation}(hi:Irreducible f)(hd:0<f.natDegree)
  (hp:f.natDegree<p){g:lEC}{a:(Polynomial L)}(ha:lEK f g a):
  lES.lE3 (C f) (lN0 g):=by
 have hC:(C f:Jet)≠0:=C_ne_zero.mpr hi.ne_zero
 have ha':algebraMap (Polynomial L) FX a≠0:=by
  intro hz
  exact ha.1 ((IsFractionRing.injective (Polynomial L) FX) (by simpa only[map_zero] using hz))
 have hu:IsUnit (C (MvPolynomial.C (algebraMap (Polynomial L) FX a)):Equation):=
  ((isUnit_iff_ne_zero.mpr ha').map (MvPolynomial.C:FX →+* Seeds)).map
   (C:Seeds →+* Equation)
 have hder:=lOj hd hp hi.ne_zero
 have hCutter:(lN0 g).coeff 1=lFN g.derivative:=by
  simp[lN0]
 have hder':lFN g.derivative≠0:=by
  rw[lOU ha]
  exact mul_ne_zero hu.ne_zero hder
 have hOrd:IsRelPrime f (lFN g.derivative):=by
  apply hi.isRelPrime_iff_not_dvd.mpr
  rw[lOU ha,hu.dvd_mul_left]
  exact fun hf=>(not_le_of_gt (natDegree_derivative_lt hd.ne')) (natDegree_le_of_dvd hf hder)
 refine⟨hC,fun h=>hder' (hCutter.symm.trans (by simp[h])), ?_⟩
 intro D hD hleft hright
 have hdeg:D.natDegree≤0:=by simpa using natDegree_le_of_dvd hleft hC
 have heq:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
 rw[heq] at hleft hright
 have h0:D.coeff 0∣f:=by simpa using (C_dvd_iff_dvd_coeff _ _).mp hleft 0
 have h1:=(C_dvd_iff_dvd_coeff _ _).mp hright 1
 rw[hCutter] at h1
 apply hD.not_isUnit
 rw[heq]
 exact(hOrd h0 h1).map (C:Equation →+* Jet)
theorem lPa(f:Equation)(hi:Irreducible f)(hd:0<f.natDegree)
  (hp:f.natDegree<p):
  ∃g a,lEK f g a∧lES.lE3 (C f) (lN0 g) ∧
   ∀z S,lFe f z S=0→ gbv (lN0 g) z S=0:=by
 obtain⟨g,a,ha⟩:=lOs f
 exact⟨g,a,ha,lN2 hi hd hp ha,fun _ _=>lN3 ha⟩
end
end lNR
end
section
namespace lNK
noncomputable section
open K1 a6C dHs lEQ Polynomial
def lNZ(P Q:Jet)(I:Ideal dJB):Prop:=
 ∀f:Equation,Irreducible f→0<f.natDegree→ C f∣P→ C f∣Q →
  toJet (C f)∈I→ ∀g a,lER.lEK f g a →
   toJet (lNR.lN0 g)∈I
end
end lNK
end
end
