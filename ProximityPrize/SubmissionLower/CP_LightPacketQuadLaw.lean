import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import Mathlib.Algebra.MvPolynomial.Polynomial

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Research6975.HighPoleChart
noncomputable section
open Polynomial Finset Research6966
open scoped Polynomial Differential BigOperators
abbrev Seed (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev RawSeed (k : Type) [Field k] := MvPolynomial (Fin 2) k[X]
abbrev Law (k : Type) [Field k] := Polynomial (RawSeed k)
variable {k : Type} [Field k]


def seedAt (z : Fin 2 → k) : RawSeed k →+* k[X] := MvPolynomial.eval (fun i => C (z i))
def atWord (z : Fin 2 → k) (S : k[X]) : Law k →+* k[X] := eval₂RingHom (seedAt z) S
def atCentre (x : k) : Law k →+* Polynomial (Seed k) := mapRingHom (MvPolynomial.map (evalRingHom x))

theorem eval_centre (x : k) (z : Fin 2 → k) (S : k[X]) (P : Law k) :
    eval₂ (MvPolynomial.eval z) (S.eval x) (atCentre x P) = (atWord z S P).eval x := by
  let l := (eval₂RingHom (MvPolynomial.eval z) (S.eval x)).comp (atCentre x)
  let r := (evalRingHom x).comp (atWord z S)
  suffices e : l=r from RingHom.congr_fun e P
  apply Polynomial.ringHom_ext
  · intro Q
    have base : (MvPolynomial.eval z).comp (MvPolynomial.map (evalRingHom x)) =
        (evalRingHom x).comp (seedAt z) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [seedAt]
      · intro i; simp [seedAt]
    simpa [l,r,atCentre,atWord] using RingHom.congr_fun base Q
  · simp [l,r,atCentre,atWord]

def seedCap (P : Law k) (u : ℕ) : Prop := ∀ j,(P.coeff j).totalDegree≤u

end
end Research6975.HighPoleChart
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace Research6975.HighCommonFactor
noncomputable section
open K1 K1_14 K1_14_1 Polynomial Finset
open K1_14_3 (liftEquation)
open HighPoleChart

/-- A cleared slope-linear equation in the native jet ring. -/
def native (A B : Law L) : Jet := C (liftEquation A)*Polynomial.X-C (liftEquation B)

private theorem mark_clear (A : Law L) (v : K) (S : Polynomial K) :
    atMark (liftEquation A) v S =
      algebraMap (Polynomial L) FX (atWord (seedPair v) (liftPoly S) A) := by
  let lift := algebraMap (Polynomial L) FX
  let first := (eval₂RingHom (graphEval v) (atX S)).comp liftEquation
  let second := lift.comp (atWord (seedPair v) (liftPoly S))
  change first A=second A
  suffices eq : first=second from RingHom.congr_fun eq _
  have seedEq : (graphEval v).comp (MvPolynomial.map lift) = lift.comp (seedAt (seedPair v)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [graphEval,seedAt]
    · intro i
      fin_cases i
      · simp [graphEval,seedAt,seedPair,seedEmbedding,lift]
      · simp [graphEval,seedAt,seedPair,seedEmbedding,lift]
  apply Polynomial.ringHom_ext
  · intro c
    simpa [first,second,liftEquation,atWord,lift] using RingHom.congr_fun seedEq c
  · simp [first,second,atWord,liftEquation,atX,lift]

theorem native_law (A B : Law L) (v : K) (S : Polynomial K) :
    jetAt (native A B) v S=0 ↔
      atWord (seedPair v) (liftPoly S) A*(liftPoly S).derivative=atWord (seedPair v) (liftPoly S) B := by
  let lift := algebraMap (Polynomial L) FX
  have eval : jetAt (native A B) v S =
      atMark (liftEquation A) v S * atX S.derivative-atMark (liftEquation B) v S := by
    change (eval₂RingHom (eval₂RingHom (graphEval v) (atX S)) (atX S.derivative)) (native A B)=_
    rw [native,map_sub,map_mul]
    simp [atMark]
  have der : atX S.derivative = lift ((liftPoly S).derivative) := by simp [atX,liftPoly,lift,derivative_map]
  rw [eval,sub_eq_zero,mark_clear,mark_clear,der,← map_mul lift,(IsFractionRing.injective (Polynomial L) FX).eq_iff]

end
end Research6975.HighCommonFactor
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Research6977.PrimitivePair
noncomputable section
open Polynomial K1 K1_14 K1_14_1 Research6975.HighPoleChart
open scoped Polynomial Classical
def scalar (g:L[X]):Law L:=C (MvPolynomial.C g)

/-- Clear common physical content from both slope coefficients, preserving
the actual equation even for words through a root of that content. -/
theorem primitive (A B:Law L) (nz:A≠0) :
    ∃ g:L[X],∃ U V:Law L,g≠0 ∧ A=scalar g*U ∧ B=scalar g*V ∧
      ∀ x:L,atCentre x U≠0 ∨ atCentre x V≠0 := by
  obtain ⟨j,e,entry⟩:∃ j e,((A.coeff j).coeff e)≠0 := by
    by_contra! h;apply nz;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
    apply MvPolynomial.ext;intro e;simpa using h j e
  generalize size:((A.coeff j).coeff e).natDegree=n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    by_cases prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0
    · exact ⟨1,A,B,one_ne_zero,by simp [scalar],by simp [scalar],prim⟩
    push Not at prim
    obtain ⟨x,aa,bb⟩:=prim
    let D:=Polynomial.X-C x
    have div (P:Law L) (zero:atCentre x P=0): scalar D∣P := by
      apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro i
      apply (MvPolynomial.C_dvd_iff_dvd_coeff ..).mpr;intro m
      apply dvd_iff_isRoot.mpr
      have h:=congrArg (fun Q:Polynomial (Seed L)=>(Q.coeff i).coeff m) zero
      simpa [atCentre,MvPolynomial.coeff_map] using h
    obtain ⟨U,eqU⟩:=div A aa
    obtain ⟨V,eqV⟩:=div B bb
    have coef:(A.coeff j).coeff e=D*(U.coeff j).coeff e := by rw [eqU,scalar,coeff_C_mul,MvPolynomial.coeff_C_mul]
    have un:(U.coeff j).coeff e≠0 := fun z=>entry (by rw [coef,z,mul_zero])
    have dn:D≠0:=X_sub_C_ne_zero x
    have less:((U.coeff j).coeff e).natDegree<n := by rw [←size,coef,natDegree_mul dn un,natDegree_X_sub_C];omega
    have live:U≠0:=fun z=>un (by simp [z])
    obtain ⟨g,Q,R,gn,first,second,good⟩:=ih _ less U V live un rfl
    exact ⟨D*g,Q,R,mul_ne_zero dn gn,by rw [eqU,first];simp [scalar,mul_assoc],
      by rw [eqV,second];simp [scalar,mul_assoc],good⟩

theorem transfer {g:L[X]} {A B U V:Law L} (gn:g≠0) (ea:A=scalar g*U) (eb:B=scalar g*V) (u:ℕ)
    (sa:seedCap A u) (sb:seedCap B u) :
    U.natDegree=A.natDegree ∧ V.natDegree=B.natDegree ∧ seedCap U u ∧ seedCap V u ∧
    ∀ z:K,∀ S:K[X],jetAt (Research6975.HighCommonFactor.native A B) z S=0 →
        jetAt (Research6975.HighCommonFactor.native U V) z S=0 := by
  have n:(MvPolynomial.C g : RawSeed L)≠0 := (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr gn
  have same (Q:Law L) : (scalar g*Q).natDegree=Q.natDegree:=natDegree_C_mul n
  have cap (P Q:Law L) (eq:P=scalar g*Q) (c:seedCap P u):seedCap Q u := by
    intro j;by_cases z:Q.coeff j=0
    · simp [z]
    have h:=c j
    rw [eq,scalar,coeff_C_mul,MvPolynomial.totalDegree_mul_of_isDomain n z,MvPolynomial.totalDegree_C,zero_add] at h
    exact h
  refine ⟨ea ▸ (same U).symm,eb ▸ (same V).symm,cap A U ea sa,cap B V eb sb,?_⟩
  intro z S mark
  have law:=(Research6975.HighCommonFactor.native_law ..).mp mark
  rw [ea,eb,map_mul,map_mul,show atWord (seedPair z) (liftPoly S) (scalar g)=g by simp [scalar,atWord,seedAt],mul_assoc] at law
  apply (Research6975.HighCommonFactor.native_law ..).mpr
  exact mul_left_cancel₀ gn law

#print axioms primitive
end
end Research6977.PrimitivePair
end

section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000
namespace Research6977.ClearedContact
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 Research6975.HighPoleChart
open K1_14_3 (ClearedSeeds ClearedEquation liftEquation IsClearing)
open K1_14_2_2_2_1 (seedDegree jetDegree seedDegree_le jetDegree_le)
open scoped Polynomial Classical
private abbrev incl:=algebraMap L[X] FX

attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra Polynomial.isLocalization in
theorem clear (f:Equation) : ∃ g a, IsClearing f g a := by
  let D := (nonZeroDivisors L[X]).map (MvPolynomial.C : L[X] →+* ClearedSeeds)
  obtain ⟨⟨g, ⟨_, d, hd, rfl⟩⟩, he⟩ := IsLocalization.surj (D.map C) f
  obtain ⟨a, ha, rfl⟩ := hd
  refine ⟨g, a, mem_nonZeroDivisors_iff_ne_zero.mp ha, ?_⟩
  change f * liftEquation (C (MvPolynomial.C a)) = liftEquation g at he
  simpa [liftEquation, mul_comm] using he.symm

theorem shape_of {f:Equation} {g:ClearedEquation} {a:L[X]} (cl:IsClearing f g a) (u:ℕ)
    (seed:∀ j,(f.coeff j).totalDegree≤u) : g.natDegree=f.natDegree ∧ seedCap g u := by
  have ij:=IsFractionRing.injective L[X] FX
  let m:=MvPolynomial.map incl (σ:=Fin 2)
  have mi:Function.Injective m:=MvPolynomial.map_injective _ ij
  have non:(MvPolynomial.C (incl a):Seeds)≠0:=(map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr ((map_ne_zero_iff _ ij).mpr cl.1)
  have dg: (liftEquation g).natDegree=g.natDegree:=natDegree_map_eq_of_injective mi _
  refine ⟨dg.symm.trans (cl.2 ▸ natDegree_C_mul non),?_⟩
  intro j
  have eq:m (g.coeff j)=MvPolynomial.C (incl a)*f.coeff j:=by
    rw [←Polynomial.coeff_map m]
    change (liftEquation g).coeff j=_
    rw [cl.2,coeff_C_mul]
  have keep:(m (g.coeff j)).totalDegree=(g.coeff j).totalDegree:=by
    unfold m MvPolynomial.totalDegree;rw [MvPolynomial.support_map_of_injective _ ij]
  rw [←keep,eq]
  exact (MvPolynomial.totalDegree_mul ..).trans (by simpa using seed j)

private theorem scale_shape (b:L[X]) (bn:b≠0) (P:Law L) (u:ℕ) (cap:seedCap P u) :
    (PrimitivePair.scalar b*P).natDegree=P.natDegree ∧ seedCap (PrimitivePair.scalar b*P) u := by
  have non : (MvPolynomial.C b:RawSeed L)≠0:=(map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr bn
  refine ⟨natDegree_C_mul non,?_⟩
  intro j;rw [PrimitivePair.scalar,coeff_C_mul]
  exact (MvPolynomial.totalDegree_mul ..).trans (by simpa using cap j)

/-- Clear denominators with a single physical scalar unit. The resulting
slope equation is associated to the actual selected factor. -/
theorem scaled (G:Jet) (slope:G.natDegree=1) (q u:ℕ) (jy:jetDegree G≤q) (sd:seedDegree G≤u):
    ∃ U V:Law L,seedCap U u ∧ seedCap V u ∧ U.natDegree≤q-1 ∧ V.natDegree≤q ∧ U≠0 ∧
      ∃ c:FX,c≠0 ∧ Research6975.HighCommonFactor.native U V=C (C (MvPolynomial.C c))*G:=by
  obtain ⟨a,s,cs⟩:=clear (G.coeff 1)
  obtain ⟨b,t,ct⟩:=clear (G.coeff 0)
  have ac:=shape_of cs u ((seedDegree_le ..).mp sd 1)
  have bc:=shape_of ct u ((seedDegree_le ..).mp sd 0)
  have gne:G≠0:=fun h=>by simp [h] at slope
  have cne:G.coeff 1≠0 := slope ▸ (show G.coeff G.natDegree≠0 by simpa using leadingCoeff_ne_zero.mpr gne)
  have d1:(G.coeff 1).natDegree≤q-1 := by
    have bound:=(jetDegree_le ..).mp jy 1 (G.coeff 1).natDegree (by simpa using leadingCoeff_ne_zero.mpr cne)
    omega
  have d0:(G.coeff 0).natDegree≤q := by
    by_cases z:G.coeff 0=0
    · simp [z]
    · simpa using (jetDegree_le ..).mp jy 0 (G.coeff 0).natDegree (by simpa using leadingCoeff_ne_zero.mpr z)
  let U:=PrimitivePair.scalar t*a
  let V:=-(PrimitivePair.scalar s*b)
  have hU:=scale_shape t ct.1 a u ac.2
  have hV:=scale_shape s cs.1 b u bc.2
  have su:seedCap U u:=hU.2
  have sv:seedCap V u:=by intro j;simpa [V,coeff_neg,MvPolynomial.totalDegree_neg] using hV.2 j
  have dy:U.natDegree≤q-1:=hU.1.trans_le (ac.1.trans_le d1)
  have dv:V.natDegree≤q:=by dsimp only [V];rw [natDegree_neg];exact hV.1.trans_le (bc.1.trans_le d0)
  let scalar (v:L[X]):Equation:=C (MvPolynomial.C (incl v))
  have eqA:liftEquation U=scalar t*(scalar s*G.coeff 1):=by dsimp only [U];rw [map_mul,cs.2];simp [scalar,PrimitivePair.scalar,liftEquation,incl]
  have eqB:liftEquation V=-(scalar s*(scalar t*G.coeff 0)):=by dsimp only [V];rw [map_neg,map_mul,ct.2];simp [scalar,PrimitivePair.scalar,liftEquation,incl]
  have un:U≠0 := by
    intro z;rw [z,map_zero] at eqA
    have nn (v:L[X]) (n:v≠0):scalar v≠0:=by
      apply C_ne_zero.mpr;apply (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr
      exact (map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr n
    exact (mul_ne_zero (nn t ct.1) (mul_ne_zero (nn s cs.1) cne)) eqA.symm
  have lin:G=C (G.coeff 0)+C (G.coeff 1)*Polynomial.X := by
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one] using G.as_sum_range_C_mul_X_pow' (n:=2) (by omega)
  have identity: Research6975.HighCommonFactor.native U V=C (scalar t*scalar s)*G := by
    rw [Research6975.HighCommonFactor.native,eqA,eqB];conv_rhs=>rw [lin]
    simp only [map_mul,map_neg];ring
  refine ⟨U,V,su,sv,dy,dv,un,incl t*incl s,mul_ne_zero
    ((map_ne_zero_iff incl (IsFractionRing.injective ..)).mpr ct.1)
    ((map_ne_zero_iff incl (IsFractionRing.injective ..)).mpr cs.1),?_⟩
  simpa only [map_mul,scalar] using identity

/-- Clear the actual selected jet factor, preserving its two ordinate caps,
its seed cap, and every one of its word identities. -/
theorem representation (G:Jet) (slope:G.natDegree=1) (q u:ℕ) (jy:jetDegree G≤q) (sd:seedDegree G≤u) :
    ∃ A B:Law L, seedCap A u ∧ seedCap B u ∧ A.natDegree≤q-1 ∧ B.natDegree≤q ∧
      (∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0) ∧
      ∀ z S,jetAt G z S=0 → jetAt (Research6975.HighCommonFactor.native A B) z S=0 := by
  obtain ⟨U,V,su,sv,dy,dv,un,c,_,identity⟩:=scaled G slope q u jy sd
  obtain ⟨d,A,B,dn,au,bv,prim⟩:=PrimitivePair.primitive U V un
  obtain ⟨yA,yB,sA,sB,on⟩:=PrimitivePair.transfer dn au bv u su sv
  refine ⟨A,B,sA,sB,yA.le.trans dy,yB.le.trans dv,prim,?_⟩
  intro z S h;apply on
  rw [identity,jetAt,eval₂_mul]; change _*jetAt G z S=0;rw [h,mul_zero]

end
end Research6977.ClearedContact
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace Research6977.RemoteResidues
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 Research6975.HighPoleChart
open scoped BigOperators Polynomial Classical

abbrev Base := MvPolynomial (Fin 3) L
abbrev Test := Polynomial Base
private abbrev φ := algebraMap K L
private abbrev σ := frobenius L p
private abbrev τ (n : ℕ) := iterateFrobenius L p n
def coords (v : K) : Fin 3→L := ![φ v,σ (φ v),σ (σ (φ v))]
def sample {n : ℕ} (z : Fin n→L) : MvPolynomial (Fin n) L[X] →+* L[X] := MvPolynomial.eval (fun i => C (z i))

/-- Extract a physical linear functional without increasing any seed degree. -/
def take {n : ℕ} (op : L[X] →ₗ[L] L) (P : MvPolynomial (Fin n) L[X]) : MvPolynomial (Fin n) L :=
  ∑ e∈P.support,MvPolynomial.monomial e (op (P.coeff e))

theorem take_coeff {n : ℕ} (op : L[X] →ₗ[L] L) (P : MvPolynomial (Fin n) L[X]) (e : Fin n→₀ℕ) :
    (take op P).coeff e=op (P.coeff e) := by
  classical
  rw [take,MvPolynomial.coeff_sum]
  by_cases mem : e∈P.support
  · simp [MvPolynomial.coeff_monomial,mem]
  · simp [MvPolynomial.coeff_monomial,mem,MvPolynomial.notMem_support_iff.mp mem]

theorem take_axis {n : ℕ} (op : L[X] →ₗ[L] L) (P : MvPolynomial (Fin n) L[X]) (k : Fin n) :
    (take op P).degreeOf k≤P.degreeOf k := by
  rw [MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
  apply sup_mono;intro e he
  rw [MvPolynomial.mem_support_iff,take_coeff] at he
  exact MvPolynomial.mem_support_iff.mpr (fun z => he (by rw [z,map_zero]))

theorem take_degree {n : ℕ} (op : L[X] →ₗ[L] L) (P : MvPolynomial (Fin n) L[X]) :
    (take op P).totalDegree≤P.totalDegree := MvPolynomial.totalDegree_finsetSum_le (fun _ he =>
      (MvPolynomial.totalDegree_monomial_le ..).trans (MvPolynomial.le_totalDegree he))

theorem take_eval {n : ℕ} (op : L[X] →ₗ[L] L) (P : MvPolynomial (Fin n) L[X]) (z : Fin n→L) :
    MvPolynomial.eval z (take op P)=op (sample z P) := by
  rw [take,map_sum,sample,MvPolynomial.eval_eq,map_sum]
  apply sum_congr rfl;intro e _
  rw [MvPolynomial.eval_monomial]
  change _=op (P.coeff e * (∏ i∈e.support,(C (z i))^(e i)))
  rw [show (∏ i∈e.support,(C (z i))^(e i))=C (∏ i∈e.support,(z i)^(e i)) by simp,
    mul_comm (P.coeff e),Polynomial.C_mul',map_smul]
  simp [Finsupp.prod,smul_eq_mul,mul_comm]

end
end Research6977.RemoteResidues
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Research6977.RemoteProjection
noncomputable section
open Polynomial Finset K1 K1_14 RemoteResidues
open scoped Polynomial Classical

theorem pair_read_fin {n:ℕ} (P : MvPolynomial (Fin (n+1)) L) (z : Fin (n+1)→L) :
    (MvPolynomial.finSuccEquiv L n P).eval₂ (MvPolynomial.eval (z ∘ Fin.succ)) (z 0)=MvPolynomial.eval z P := by
  let φ := MvPolynomial.eval (z ∘ Fin.succ)
  have e := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x:=z∘Fin.succ) P (MvPolynomial.C (z 0))
  have vector : Fin.cases (z 0) (z ∘ Fin.succ)=z := by funext i;refine Fin.cases rfl (fun j => rfl) i
  have h := Polynomial.eval₂_at_apply (p:=MvPolynomial.finSuccEquiv L n P) φ (MvPolynomial.C (z 0))
  rw [show φ (MvPolynomial.C (z 0))=z 0 from MvPolynomial.eval_C ..] at h
  exact h.trans (by simpa only [MvPolynomial.eval_C,vector] using e)

theorem pair_read (P : Base) (z : Fin 3→L) :
    (MvPolynomial.finSuccEquiv L 2 P).eval₂ (MvPolynomial.eval (z ∘ Fin.succ)) (z 0)=MvPolynomial.eval z P := pair_read_fin P z

end
end Research6977.RemoteProjection
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.SingularRay
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 Research6975.HighPoleChart RemoteResidues
open scoped Polynomial Classical
private abbrev φ:=algebraMap K L
abbrev R := MvPolynomial (Fin 3) L
abbrev Wide := MvPolynomial (Fin 3) L[X]
private def seed (x:L) : RawSeed L→+*Wide :=
  (MvPolynomial.rename Fin.succ).toRingHom.comp (MvPolynomial.map (taylorAlgHom x).toRingHom)
private def line (w:L) : Wide := MvPolynomial.C (C w)+MvPolynomial.C Polynomial.X*MvPolynomial.X 0

/-- Substitute X=x+h and Y=w+h t, keeping the slope t as a formal
variable. The other two coordinates are the original seeds. -/
def ray (x w:L) : Law L→+*Wide := eval₂RingHom (seed x) (line w)
def term (P:Law L) (x w:L) (m:ℕ) : R := take (Polynomial.lcoeff L m) (ray x w P)
def symbol (A B:Law L) (x w:L) (m:ℕ) : R := MvPolynomial.X 0*term A x w m-term B x w m
def Usable (A B:Law L) (x w:L) := ∃ m,(∀ j<m,term A x w j=0 ∧ term B x w j=0) ∧ symbol A B x w m≠0

private theorem seed_axis (x:L) (P:RawSeed L) (k:Fin 2) :
    (seed x P).degreeOf k.succ≤P.totalDegree := by
  unfold seed;change ((MvPolynomial.rename Fin.succ) _).degreeOf k.succ≤_
  rw [MvPolynomial.degreeOf_rename_of_injective (Fin.succ_injective _) k]
  exact (MvPolynomial.degreeOf_le_totalDegree ..).trans (Finset.sup_mono (MvPolynomial.support_map_subset ..))
private theorem seed_zero (x:L) (P:RawSeed L) : (seed x P).degreeOf 0=0 := by
  by_contra ne
  obtain ⟨j,_,bad⟩:=Finset.mem_image.mp (MvPolynomial.vars_rename Fin.succ _ (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr ne))
  exact Fin.succ_ne_zero j bad

private theorem line_axis (w:L) (i:Fin 3) : (line w).degreeOf i ≤ (if i=0 then 1 else 0) := by
  unfold line
  apply (MvPolynomial.degreeOf_add_le ..).trans (max_le _ _)
  · simp
  · apply (MvPolynomial.degreeOf_mul_le ..).trans
    rw [MvPolynomial.degreeOf_C,zero_add,MvPolynomial.degreeOf_X]

private theorem term_axes (P:Law L) (x w:L) (m u:ℕ) (cap:seedCap P u) :
    (term P x w m).degreeOf 0≤P.natDegree ∧ ∀ k:Fin 2,(term P x w m).degreeOf k.succ≤u := by
  have lim (k:Fin 3) : (ray x w P).degreeOf k ≤ if k=0 then P.natDegree else u := by
    change (P.eval₂ (seed x) (line w)).degreeOf k≤_
    rw [eval₂_eq_sum_range];apply (MvPolynomial.degreeOf_sum_le ..).trans
    apply Finset.sup_le;intro j hj
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    refine Fin.cases ?_ (fun i=>?_) k
    · have s:=seed_zero x (P.coeff j)
      have pow:= (MvPolynomial.degreeOf_pow_le 0 (line w) j).trans (Nat.mul_le_mul_left j (line_axis w 0))
      simp at pow ⊢
      rw [s,zero_add];exact pow.trans (Nat.le_of_lt_succ (mem_range.mp hj))
    · have pow:= (MvPolynomial.degreeOf_pow_le i.succ (line w) j).trans (Nat.mul_le_mul_left j (line_axis w i.succ))
      simp at pow ⊢
      rw [pow,Nat.add_zero];exact (seed_axis x _ i).trans (cap j)
  exact ⟨(take_axis ..).trans ((lim 0).trans (by simp)),fun k=>(take_axis ..).trans ((lim k.succ).trans (by simp))⟩

theorem bounds (A B:Law L) (x w:L) (m u q:ℕ) (sa:seedCap A u) (sb:seedCap B u)
    (ya:A.natDegree+1≤q) (yb:B.natDegree≤q) :
    (symbol A B x w m).degreeOf 0≤q ∧ ∀ k:Fin 2,(symbol A B x w m).degreeOf k.succ≤u := by
  have a:=term_axes A x w m u sa;have b:=term_axes B x w m u sb
  constructor
  · apply (MvPolynomial.degreeOf_sub_le ..).trans (max_le _ (b.1.trans yb))
    exact (MvPolynomial.degreeOf_mul_le ..).trans (by simp;omega)
  · intro k
    apply (MvPolynomial.degreeOf_sub_le ..).trans (max_le _ (b.2 k))
    exact (MvPolynomial.degreeOf_mul_le ..).trans (by simpa [MvPolynomial.degreeOf_X,Fin.succ_ne_zero] using a.2 k)

private def flip : Wide→+*Polynomial R :=
  MvPolynomial.eval₂Hom (mapRingHom (MvPolynomial.C : L→+*R)) (fun j=>C (MvPolynomial.X j))
private theorem coeff_flip (P:Wide) (m:ℕ) : (flip P).coeff m=take (Polynomial.lcoeff L m) P := by
  apply MvPolynomial.funext;intro z
  rw [take_eval]
  have lhs:=(mapRingHom (MvPolynomial.eval z)).comp flip
  have eq:(mapRingHom (MvPolynomial.eval z)).comp flip=sample z := by
    apply MvPolynomial.ringHom_ext
    · intro p;simp [flip,sample,Polynomial.map_map,show (MvPolynomial.eval z).comp (MvPolynomial.C : L→+*R)=RingHom.id L by ext a;simp]
    · intro j;simp [flip,sample]
  exact (coeff_map (MvPolynomial.eval z) m).symm.trans (congrArg (fun g:L[X]=>g.coeff m) (RingHom.congr_fun eq P))

private def varying (T:L[X]) (z:Fin 2→L) : R→+*L[X] :=
  MvPolynomial.eval₂Hom C (Fin.cases T (fun i=>C (z i)))
private def read (T:L[X]) (z:Fin 2→L) : Wide→+*L[X] := (eval₂RingHom (varying T z) Polynomial.X).comp flip

private theorem leading (W:Wide) (m:ℕ) (T:L[X]) (z:Fin 2→L)
    (low:∀ j<m,take (Polynomial.lcoeff L j) W=0) :
    Polynomial.X^m∣read T z W ∧ (read T z W).coeff m=MvPolynomial.eval (Fin.cases (T.eval 0) z) (take (Polynomial.lcoeff L m) W) := by
  have div : Polynomial.X^m∣flip W := X_pow_dvd_iff.mpr (fun j hj=> (coeff_flip W j).trans (low j hj))
  obtain ⟨V,eq⟩:=div
  let f:=eval₂RingHom (varying T z) Polynomial.X
  have ev:f (Polynomial.X^m*V)=Polynomial.X^m*f V := by simp [f]
  have val:read T z W=Polynomial.X^m*f V:=by change f (flip W)=_;rw [eq,ev]
  refine ⟨⟨_,val⟩,?_⟩
  rw [val,←coeff_flip,eq]
  simp only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self]
  change (f V).coeff 0=MvPolynomial.eval _ (V.coeff 0)
  have a:(evalRingHom (0:L)).comp f=(MvPolynomial.eval (Fin.cases (T.eval 0) z)).comp (evalRingHom (0:R)) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply,f,coe_eval₂RingHom,eval₂_C,coe_evalRingHom,eval_C]
      have b:(evalRingHom (0:L)).comp (varying T z)=MvPolynomial.eval (Fin.cases (T.eval 0) z) := by
        apply MvPolynomial.ringHom_ext
        · intro v;simp [varying]
        · intro i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [varying]
      exact RingHom.congr_fun b p
    · simp [f]
  simpa [coeff_zero_eq_eval_zero] using RingHom.congr_fun a V

private theorem read_ray (P:Law L) (x w:L) (S T:L[X]) (z:Fin 2→L)
    (lineEq:taylor x S=C w+Polynomial.X*T) :
    read T z (ray x w P)=taylor x (atWord z S P) := by
  let a:=(read T z).comp (ray x w)
  let b:=(taylorAlgHom x).toRingHom.comp (atWord z S)
  have hX (c:L[X]):read T z (MvPolynomial.C c)=c := by simp [read,flip,varying,Polynomial.eval₂_map]
  have hvar (j:Fin 3):read T z (MvPolynomial.X j)=Fin.cases T (fun i=>C (z i)) j := by simp [read,flip,varying]
  have eq:a=b := by
    apply Polynomial.ringHom_ext
    · intro p
      have base:(read T z).comp (seed x)=(taylorAlgHom x).toRingHom.comp (seedAt z) := by
        apply MvPolynomial.ringHom_ext
        · intro c;simp [seed,seedAt,hX]
        · intro j;simp [seed,seedAt,hvar]
      simpa [a,b,ray,atWord] using RingHom.congr_fun base p
    · simp [a,b,ray,atWord,line,hX,hvar,lineEq]
  exact RingHom.congr_fun eq P

/-- Read the ray along a constant test slope. This identifies the first
two symbolic coefficients with the physical value and directional derivative. -/
theorem evaluate_term (P:Law L) (x w t:L) (z:Fin 2→L) (m:ℕ) :
    MvPolynomial.eval (Fin.cases t z) (term P x w m) =
      (taylor x (atWord z (C w+(Polynomial.X-C x)*C t) P)).coeff m := by
  let v : Fin 3→L := Fin.cases t z
  have same:read (C t) z=sample v := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [read,flip,varying,sample,Polynomial.eval₂_map]
    · intro j;refine Fin.cases ?_ (fun i=>?_) j <;> simp [read,flip,varying,sample,v]
  rw [term,take_eval]
  change ((sample v) (ray x w P)).coeff m=_
  rw [←same,read_ray P x w (C w+(Polynomial.X-C x)*C t) (C t) z]
  simp only [taylor_apply,add_comp,C_comp,mul_comp,sub_comp,X_comp];ring

/-- Every genuine hit satisfies the lowest nonvanishing order constraint,
even at a multiple physical base point. -/
theorem constraint (A B:Law L) (x w:L) (z:Fin 2→L) (S:L[X]) (m:ℕ)
    (word:S.eval x=w) (law:atWord z S A*S.derivative=atWord z S B)
    (low:∀ j<m,term A x w j=0 ∧ term B x w j=0) :
    MvPolynomial.eval (Fin.cases (S.derivative.eval x) z) (symbol A B x w m)=0 := by
  let P:=taylor x S
  have root:(Polynomial.X:L[X])∣P-C w := X_dvd_iff.mpr (by simp [P,word,taylor_coeff_zero])
  obtain ⟨T,e⟩:=root
  have eq:taylor x S=C w+Polynomial.X*T:=by change P=C w+Polynomial.X*T;linear_combination e
  have t:T.eval 0=S.derivative.eval x := by
    have h:=congrArg (fun f:L[X]=>f.derivative.eval 0) eq
    simpa [←taylor_derivative,taylor_eval,derivative_mul] using h.symm
  have a:=leading (ray x w A) m T z (fun j h=>(low j h).1)
  have b:=leading (ray x w B) m T z (fun j h=>(low j h).2)
  have ode:=congrArg (taylorAlgHom x) law
  rw [map_mul] at ode
  change taylor x (atWord z S A)*taylor x S.derivative=taylor x (atWord z S B) at ode
  rw [←read_ray A x w S T z eq,←read_ray B x w S T z eq] at ode
  obtain ⟨Q,hQ⟩:=a.1
  have coef:=congrArg (fun f:L[X]=>f.coeff m) ode
  rw [hQ,mul_assoc,coeff_X_pow_mul'] at coef
  simp only [le_refl,ite_true,Nat.sub_self,mul_coeff_zero,taylor_coeff_zero] at coef
  have at0:=a.2
  rw [hQ,coeff_X_pow_mul'] at at0
  simp only [le_refl,ite_true,Nat.sub_self] at at0
  rw [b.2,at0,t] at coef
  simp only [symbol,map_sub,map_mul,MvPolynomial.eval_X,Fin.cases_zero,sub_eq_zero]
  simpa only [term,mul_comm] using coef

#print axioms constraint
end
end Research6977.SingularRay
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Research6977.RadialOrder
noncomputable section
open Polynomial Finset K1 K1_14 Research6975.HighPoleChart SingularRay
open scoped Polynomial Classical

private def shifted (P : Law L) (x w : L) (z : Fin 2 → L) : L[X][X] :=
  taylor (C w) ((P.map (seedAt z)).map (taylorAlgHom x).toRingHom)

private def diagonal (P : Law L) (x w : L) (z : Fin 2 → L) (j : ℕ) : L[X] :=
  ∑ b ∈ range (j+1), monomial b (((shifted P x w z).coeff b).coeff (j-b))

private theorem read (P : Law L) (x w t : L) (z : Fin 2 → L) (j : ℕ) :
    (diagonal P x w z j).eval t = MvPolynomial.eval (Fin.cases t z) (term P x w j) := by
  rw [evaluate_term]
  let H := shifted P x w z
  have eq : taylor x (atWord z (C w+(Polynomial.X-C x)*C t) P) = H.eval (Polynomial.X*C t) := by
    change (taylorAlgHom x) (P.eval₂ (seedAt z) (C w+(Polynomial.X-C x)*C t))=_
    rw [Polynomial.eval₂_eq_eval_map]
    change (taylorAlgHom x).toRingHom ((P.map (seedAt z)).eval (C w+(Polynomial.X-C x)*C t))=_
    rw [←Polynomial.eval_map_apply (taylorAlgHom x).toRingHom]
    simp only [H,shifted,taylor_apply,eval_comp,eval_add,eval_X,eval_C,map_add,map_mul,map_sub]
    simp [taylor_X,taylor_C,add_comm,add_sub_cancel_right]
  rw [eq]
  let b (i:ℕ) := (H.coeff i * (Polynomial.X*C t)^i).coeff j
  have val : (H.eval (Polynomial.X*C t)).coeff j=∑ i∈range (H.natDegree+1),b i := by
    rw [eval_eq_sum_range,finsetSum_coeff]
  have c (i:ℕ) : b i=if i≤j then (H.coeff i).coeff (j-i)*t^i else 0 := by
    simp only [b,mul_pow,←C_pow,←mul_assoc,coeff_mul_C,coeff_mul_X_pow']
    split_ifs <;> simp
  rw [val,diagonal,eval_finsetSum]
  apply sum_congr_of_eq_on_inter
  · intro i hi hout
    have zc:H.coeff i=0:=coeff_eq_zero_of_natDegree_lt (by simpa using hout)
    change (monomial i ((H.coeff i).coeff (j-i))).eval t=0
    rw [zc,coeff_zero,monomial_zero_right,eval_zero]
  · intro i hi hout
    rw [c,ite_eq_right (by simpa using hout)]
  · intro i hi hj
    rw [c,ite_eq_left (by simpa using hi),eval_monomial]

private theorem diag_coeff (P : Law L) (x w : L) (z : Fin 2 → L) (j b : ℕ) :
    (diagonal P x w z j).coeff b=if b≤j then ((shifted P x w z).coeff b).coeff (j-b) else 0 := by
  rw [diagonal,finsetSum_coeff]
  by_cases hb:b≤j
  · rw [ite_eq_left hb,Finset.sum_eq_single b] <;> simp_all [coeff_monomial]
  · rw [ite_eq_right hb];apply sum_eq_zero;intro i hi
    exact coeff_monomial_of_ne _ (by have := mem_range.mp hi;omega)

private theorem top (P : Law L) (x w : L) (z : Fin 2 → L) (j : ℕ) :
    (diagonal P x w z j).coeff j =
      MvPolynomial.eval z ((taylor (MvPolynomial.C w) (atCentre x P)).coeff j) := by
  rw [diag_coeff,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  have same : (evalRingHom x).comp (seedAt z) = (MvPolynomial.eval z).comp (MvPolynomial.map (evalRingHom x)) := by
    apply MvPolynomial.ringHom_ext
    · intro v;simp [seedAt]
    · intro i;simp [seedAt]
  have eq : (evalRingHom (0:L)).comp (taylorAlgHom x).toRingHom=evalRingHom x := by
    ext v <;> simp [taylor_X]
  have pol : (shifted P x w z).map (evalRingHom 0) =
      (taylor (MvPolynomial.C w) (atCentre x P)).map (MvPolynomial.eval z) := by
    simp only [shifted,map_taylor,coe_evalRingHom,eval_C,MvPolynomial.eval_C,Polynomial.map_map,eq,atCentre,coe_mapRingHom,same]
    rw [←RingHom.comp_assoc,eq,same]
  have h:=congrArg (fun Q : L[X]=>Q.coeff j) pol
  simpa only [coeff_map,coe_evalRingHom] using h

theorem slope_bound (A B : Law L) (x w : L) (j : ℕ) :
    (symbol A B x w j).degreeOf 0 ≤ j+1 := by
  let H := MvPolynomial.finSuccEquiv L 2 (symbol A B x w j)
  rw [←MvPolynomial.natDegree_finSuccEquiv]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro b hb; apply MvPolynomial.funext; intro z
  have pol : H.map (MvPolynomial.eval z) =
      Polynomial.X*diagonal A x w z j-diagonal B x w z j := by
    apply Polynomial.funext;intro t
    rw [eval_map,eval_sub,eval_mul,eval_X,read,read]
    have v:=RemoteProjection.pair_read (symbol A B x w j) (Fin.cases t z)
    have vec : (Fin.cases t z) ∘ Fin.succ=z := by funext i;rfl
    rw [vec] at v
    simpa only [H,symbol,map_sub,map_mul,MvPolynomial.eval_X,Fin.cases_zero] using v
  have get:=congrArg (fun Q:L[X]=>Q.coeff b) pol
  obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  simpa only [H,coeff_map,coeff_sub,coeff_X_mul,diag_coeff,ite_eq_right (show ¬c≤j by omega),ite_eq_right (show ¬c+1≤j by omega),sub_self,map_zero] using get

/-- At the first possible radial order m, the vertical fiber of A has
multiplicity at least m+1 at w, and the fiber of B has multiplicity at least m. -/
theorem orders (A B:Law L) (x w:L) (m:ℕ)
    (below : ∀ j<m,term A x w j=0 ∧ term B x w j=0)
    (rad : ¬Usable A B x w) :
    (∀ j≤m,(taylor (MvPolynomial.C w) (atCentre x A)).coeff j=0) ∧
    ∀ j<m,(taylor (MvPolynomial.C w) (atCentre x B)).coeff j=0 := by
  have low (P : Law L) (j:ℕ) (zero:term P x w j=0) :
      (taylor (MvPolynomial.C w) (atCentre x P)).coeff j=0 := by
    apply MvPolynomial.funext;intro z
    rw [←top]
    have van : diagonal P x w z j=0 := Polynomial.funext (by intro t;rw [read,zero,map_zero,eval_zero])
    rw [van,coeff_zero,map_zero]
  have sym:symbol A B x w m=0:=by by_contra nz;exact rad ⟨m,below,nz⟩
  refine ⟨?_,fun j hj=>low B j (below j hj).2⟩
  intro j hj
  rcases lt_or_eq_of_le hj with less|rfl
  · exact low A j (below j less).1
  apply MvPolynomial.funext;intro z
  have eq : Polynomial.X*diagonal A x w z j=diagonal B x w z j := by
    apply Polynomial.funext;intro t
    rw [eval_mul,eval_X,read,read]
    have h:=congrArg (MvPolynomial.eval (Fin.cases t z)) sym
    simpa only [symbol,map_sub,map_mul,map_zero,MvPolynomial.eval_X,Fin.cases_zero,sub_eq_zero] using h
  have h:=congrArg (fun Q:L[X]=>Q.coeff (j+1)) eq
  rw [coeff_X_mul,diag_coeff B,ite_eq_right (by omega),top] at h
  simpa using h

end
end Research6977.RadialOrder
end

section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Research6977.RadialTemplate
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Research6975.HighPoleChart SingularRay
open scoped Polynomial Classical
private abbrev φ := algebraMap K L

theorem first {A B:Law L} {x w:L} (rad:¬Usable A B x w) :
    ∀ n<1, term A x w n=0 ∧ term B x w n=0 := by
  have sym : symbol A B x w 0=0 := by by_contra nz;exact rad ⟨0,by simp,nz⟩
  have cap (P:Law L) (t:L) (z:Fin 2→L) : MvPolynomial.eval (Fin.cases t z) (term P x w 0)=
      (atWord z (C w) P).eval x := by
    rw [evaluate_term,taylor_coeff_zero]
    have val : (C w+(Polynomial.X-C x)*C t).eval x=w := by simp
    rw [←eval_centre x z _ P,val,←eval_centre x z (C w) P,eval_C]
  have constants (z:Fin 2→L) (t:L) : t*(atWord z (C w) A).eval x-(atWord z (C w) B).eval x=0 := by
    have h:=congrArg (MvPolynomial.eval (Fin.cases t z)) sym
    simpa only [symbol,map_sub,map_mul,MvPolynomial.eval_X,Fin.cases_zero,cap,map_zero] using h
  have kill (P:Law L) (hz:∀ z,(atWord z (C w) P).eval x=0) : term P x w 0=0 := by
    apply MvPolynomial.funext;intro v
    have e:Fin.cases (v 0) (v ∘ Fin.succ)=v:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [←e,cap,hz,map_zero]
  have low (n:ℕ) (h:n<1) : term A x w n=0 ∧ term B x w n=0 := by
    rw [show n=0 by omega]
    exact ⟨kill A (fun z=>by linear_combination constants z 1-constants z 0),
      kill B (fun z=>by linear_combination -constants z 0)⟩
  exact low

end
end Research6977.RadialTemplate
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.QuadraticAlternatives
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineSource LineContact AlternativeSource Research6975.HighPoleChart
open CurvatureSquares (Ordinate zView ordEval)
open scoped Polynomial Classical
private abbrev φ:=algebraMap K L
private abbrev τ (n:ℕ):=iterateFrobenius L p n
private abbrev Bi:=Polynomial L[X]
private abbrev graph:= (K1_14.frobeniusGraph (F:=L) p).toRingHom
def embed:Bi→+*Raw L:=mapRingHom (mapRingHom (Polynomial.C : L→+*L[X]))

def plane {width extraY:ℕ} (F:Bi) (y:F.natDegree≤1+extraY) (s:∀ j,(F.coeff j).natDegree≤width) : Equation L width extraY :=
  ⟨embed F,natDegree_map_le.trans y,by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
    change ((Bivariate.swap (embed F)).coeff j).coeff i=_
    rw [CurvatureSquares.coeff_swap]
    simp only [embed,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt ((s i).trans_lt hj),map_zero,coeff_zero]⟩

theorem cancel (F:Bi) (fn:F≠0) (x:L) :
    ∀ V,phys (Polynomial.X-C x)∣embed F*V → phys (Polynomial.X-C x)∣V := by
  let j:=F.natDegree
  have nz:F.coeff j≠0:=by simpa [j] using leadingCoeff_ne_zero.mpr fn
  let b:=(F.coeff j).natDegree
  have c:(F.coeff j).coeff b≠0:=by simpa [b] using leadingCoeff_ne_zero.mpr nz
  apply cancel_coeff _ _ j b
  change IsCoprime ((((F.map (mapRingHom (Polynomial.C : L→+*L[X]))).coeff j).coeff b)) _
  simp only [coeff_map,coe_mapRingHom]
  refine ⟨C (((F.coeff j).coeff b)⁻¹),0,?_⟩
  rw [zero_mul,add_zero,←C_mul,inv_mul_cancel₀ c,map_one]

theorem evaluated (F:Bi) (s x:L) (S:L[X]) :
    (sample s S (embed F)).eval x=(F.map (evalRingHom s)).eval (S.eval x) := by
  let lhs:=(evalRingHom x).comp ((sample s S).comp embed)
  let rhs:=(evalRingHom (S.eval x)).comp (mapRingHom (evalRingHom s))
  suffices eq:lhs=rhs from RingHom.congr_fun eq F
  apply Polynomial.ringHom_ext
  · intro c;simp [lhs,rhs,sample,embed,eval_map_apply]
  · simp [lhs,rhs,sample,embed]

end
end Research6977.QuadraticAlternatives
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Research6977.DeepFiber
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 Research6975.HighPoleChart SingularRay LineBlocks LineRank LineContact AlternativeSource
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
private abbrev graph := (K1_14.frobeniusGraph (F:=L) p).toRingHom

/-- Remove the known multiplicity at the received value. The alternate has
ordinate degree at most one plus the excess allowed in the right side. -/
theorem vertical_alternates {extraY : ℕ} (v:ℕ) (small:v<p) {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (A B:Law L) (i:I) (j:ℕ) (ya:(atCentre (nodeL i) A).natDegree≤j) (yb:B.natDegree≤j+1+extraY) (seed:seedCap B v)
    (prim : atCentre (nodeL i) A ≠ 0 ∨ atCentre (nodeL i) B ≠ 0)
    (low : ∀ h<j, term A (nodeL i) (φ (M.word i)) h=0 ∧ term B (nodeL i) (φ (M.word i)) h=0)
    (rad : ¬Usable A B (nodeL i) (φ (M.word i)))
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    ∃ f:Equation L (v*(p+1)) extraY,(∀ V,phys (Polynomial.X-C (nodeL i))∣f.form*V → phys (Polynomial.X-C (nodeL i))∣V) ∧
      ∀ z∈T,(F.scalar z).eval (node i)≠M.word i → Polynomial.X-C (nodeL i)∣sample (φ (M.label z)) (liftPoly (F.scalar z)) f.form := by
  let x:=nodeL i
  let w:=φ (M.word i)
  have jet:=RadialOrder.orders A B x w j low rad
  have az:atCentre x A=0 := by
    apply (taylor_eq_zero (MvPolynomial.C w) _).mp
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro n;rw [coeff_zero]
    by_cases h:n≤j
    · exact jet.1 n h
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_taylor ..).le.trans_lt (ya.trans_lt (by omega)))
  let H:=atCentre x B
  let P:=H.map graph
  have hn:H≠0:=prim.resolve_left (fun ne=>ne az)
  have limits (n:ℕ):(H.coeff n).totalDegree≤v := by
    change ((B.map (MvPolynomial.map (evalRingHom x))).coeff n).totalDegree≤_
    rw [coeff_map];exact (Finset.sup_mono (MvPolynomial.support_map_subset ..)).trans (seed n)
  have pn:P≠0 := by
    intro zero
    have h:=congrArg (fun p:ContactBasis.Bi L=>p.coeff H.natDegree) zero
    change (H.map graph).coeff H.natDegree=(0:ContactBasis.Bi L).coeff H.natDegree at h
    rw [coeff_map,coeff_zero] at h
    apply K1_14.frobeniusGraph_ne_zero p (by decide) _ _ (((MvPolynomial.degreeOf_le_totalDegree ..).trans (limits _)).trans_lt small) h
    simpa using leadingCoeff_ne_zero.mpr hn
  have seedP : (Bivariate.swap P).natDegree≤v*(p+1) := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro n big
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro b
    rw [CurvatureSquares.coeff_swap];change ((H.map graph).coeff b).coeff n=_
    rw [coeff_map,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((K1_14.frobeniusGraph_degree p v v _ ((MvPolynomial.degreeOf_le_totalDegree ..).trans (limits b))
      ((MvPolynomial.degreeOf_le_totalDegree ..).trans (limits b))).trans_lt ((by nlinarith : v+p*v≤v*(p+1)).trans_lt big))
  have div : Polynomial.X^j ∣ taylor (C w) P := by
    apply X_pow_dvd_iff.mpr;intro n lt
    have eq := congrArg graph (jet.2 n lt)
    have cg : graph (MvPolynomial.C w)=C w := by simp [graph,K1_14.frobeniusGraph]
    rw [←cg,←map_taylor,coeff_map];exact eq.trans (map_zero _)
  obtain ⟨V,hV⟩:=div
  let Q:=taylor (-C w) V
  have eq:P=(Polynomial.X-C (C w))^j*Q := by
    have undo:=congrArg (taylor (-C w)) hV
    simpa [Q,taylor_taylor,taylor_mul,taylor_pow,taylor_X,sub_eq_add_neg] using undo
  have qn:Q≠0:=fun z=>pn (eq.trans (by rw [z,mul_zero]))
  have power:((Polynomial.X-C (C w))^j : ContactBasis.Bi L)≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have deg:Q.natDegree≤1+extraY := by
    have bound:P.natDegree≤j+1+extraY:=natDegree_map_le.trans (natDegree_map_le.trans yb)
    rw [eq,natDegree_mul power qn,natDegree_pow,natDegree_X_sub_C,Nat.mul_one] at bound
    omega
  have qwidth:(Bivariate.swap Q).natDegree≤v*(p+1) := by
    have dv:Bivariate.swap Q∣Bivariate.swap P:=map_dvd Bivariate.swap.toRingHom (eq ▸ dvd_mul_left ..)
    exact (natDegree_le_of_dvd dv ((map_ne_zero_iff _ Bivariate.swap.injective).mpr pn)).trans seedP
  have coeffs (b:ℕ):(Q.coeff b).natDegree≤v*(p+1) := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro n big
    rw [←CurvatureSquares.coeff_swap,coeff_eq_zero_of_natDegree_lt (qwidth.trans_lt big),coeff_zero]
  refine ⟨QuadraticAlternatives.plane Q deg coeffs,QuadraticAlternatives.cancel Q qn _,?_⟩
  intro z hz miss
  let a:=φ (M.label z)
  let S:=liftPoly (F.scalar z)
  let v:=S.eval x
  have nv:v≠w:=fun h=>miss (φ.injective (((Polynomial.eval_map_apply φ _).symm).trans h))
  have ode:=congrArg (evalRingHom x) ((Research6975.HighCommonFactor.native_law ..).mp (law z hz))
  simp only [map_mul,coe_evalRingHom,←eval_centre] at ode
  rw [az,eval₂_zero,zero_mul] at ode
  have g:(evalRingHom a).comp graph=MvPolynomial.eval (seedPair (M.label z)) := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [graph,K1_14.frobeniusGraph]
    · intro h;fin_cases h <;> simp [graph,K1_14.frobeniusGraph,seedPair,a]
  have hit:(P.map (evalRingHom a)).eval v=0 := by
    change ((H.map graph).map (evalRingHom a)).eval v=_
    rw [Polynomial.map_map,g,eval_map];exact ode.symm
  rw [eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hit
  have root := (mul_eq_zero.mp hit).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (by simpa using nv)))
  apply dvd_iff_isRoot.mpr
  change (sample a S (QuadraticAlternatives.embed Q)).eval x=0
  rw [QuadraticAlternatives.evaluated];exact root

theorem alternative_with (v:ℕ) (small:v<p) {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (A B:Law L) (i:I) (j:ℕ) (ya:A.natDegree≤j) (yb:B.natDegree≤j+1) (seed:seedCap B v)
    (prim : atCentre (nodeL i) A ≠ 0 ∨ atCentre (nodeL i) B ≠ 0)
    (low : ∀ h<j, term A (nodeL i) (φ (M.word i)) h=0 ∧ term B (nodeL i) (φ (M.word i)) h=0)
    (rad : ¬Usable A B (nodeL i) (φ (M.word i)))
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    ∃ f:Equation L (v*(p+1)),(∀ V,phys (Polynomial.X-C (nodeL i))∣f.form*V → phys (Polynomial.X-C (nodeL i))∣V) ∧
      ∀ z∈T,(F.scalar z).eval (node i)≠M.word i → Polynomial.X-C (nodeL i)∣sample (φ (M.label z)) (liftPoly (F.scalar z)) f.form := by
  exact vertical_alternates (extraY:=0) v small M F T A B i j (natDegree_map_le.trans ya) yb seed prim low rad law

end
end Research6977.DeepFiber
end
