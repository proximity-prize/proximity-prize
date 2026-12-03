import ProximityPrize.SubmissionLower.CP_CubicContactWindows
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option Elab.async false

-- merge9 module CP_CubicContactLaw
section Merged_CP_CubicContactLaw

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Research6977.MixedCubicElimination
noncomputable section
open Polynomial Finset K1 K1_14 Lower6960
open CurvatureSquares (Ordinate zView ordEval)
abbrev JetRow:=Polynomial Ordinate
private noncomputable instance ordRing : CommRing Ordinate := inferInstanceAs (CommRing (Polynomial (CurvatureSquares.Bi L)))
private noncomputable instance rowRing : CommRing JetRow := inferInstanceAs (CommRing (Polynomial Ordinate))
open scoped Polynomial Classical

/-- Homogeneous substitution for the slope. This also evaluates correctly
at a tag where both coefficients of the slope equation vanish. -/
def cleared {R:Type*} [CommRing R] (a b:R) (Q:R[X]):R:=
  ∑ i∈range (Q.natDegree+1),Q.coeff i*b^i*a^(Q.natDegree-i)

theorem evaluate {R S:Type*} [CommRing R] [CommRing S] (φ:R→+*S) (a b:R) (Q:R[X]) (v:S)
    (law:φ a*v=φ b):φ (cleared a b Q)=(φ a)^Q.natDegree*Q.eval₂ φ v:=by
  rw [cleared,map_sum,eval₂_eq_sum_range' φ (Nat.lt_succ_self _) v,mul_sum]
  apply sum_congr rfl;intro i hi
  simp only [map_mul,map_pow,←law,mul_pow]
  have fit:i≤Q.natDegree:=Nat.le_of_lt_succ (mem_range.mp hi)
  calc _=(φ a^i*φ a^(Q.natDegree-i))*(φ (Q.coeff i)*v^i):=by ring
       _=_:=by rw [←pow_add,Nat.add_sub_of_le fit]

def law {R:Type*} [CommRing R] (a b:R):R[X]:=C a*Polynomial.X-C b

theorem slope_one {R:Type*} [CommRing R] [IsDomain R] {a b:R} (an:a≠0):(law a b).natDegree=1:=by
  unfold law
  exact natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X _ an,natDegree_C];decide) |>.trans (natDegree_C_mul_X _ an)

theorem nonzero {R:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (a b:R) (an:a≠0) (ir:Irreducible (law a b)) {Q:R[X]} (clean:¬law a b∣Q):cleared a b Q≠0:=by
  let ι:=algebraMap R (FractionRing R)
  have inj:Function.Injective ι:=IsFractionRing.injective ..
  have na:ι a≠0:=fun z=>an (inj ((map_zero ι).symm ▸ z))
  let v:=ι b/ι a
  have eq:ι a*v=ι b:=by dsimp [v];field_simp
  intro zero
  have root:Q.eval₂ ι v=0:=by
    have z:=evaluate ι a b Q v eq
    rw [zero,map_zero] at z;exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ na)
  have linear:(law a b).map ι=C (ι a)*(Polynomial.X-C v):=by
    rw [law,Polynomial.map_sub,Polynomial.map_mul,map_X,map_C,map_C,mul_sub,←C_mul,eq]
  have dvd:Polynomial.X-C v∣Q.map ι:=dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot,eval_map];exact root)
  have assoc:Associated ((law a b).map ι) (Polynomial.X-C v):=by
    rw [linear,mul_comm];exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr na).map C)
  apply clean
  exact (ir.isPrimitive (slope_one an ▸ one_ne_zero)).dvd_of_fraction_map_dvd_fraction_map (assoc.dvd.trans dvd)

private theorem inner {R:Type} [CommRing R] (P:R[X][X]) (i:ℕ):
    (P.coeff i).natDegree≤(Bivariate.swap P).natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
  rw [←CurvatureSquares.coeff_swap P,coeff_eq_zero_of_natDegree_lt hj,coeff_zero]

private def shear:JetRow→+*JetRow:=eval₂RingHom (Polynomial.C:Ordinate→+*JetRow) (C (Polynomial.X:Ordinate)*(Polynomial.X:JetRow))
def joint:JetRow→+*JetRow:=Bivariate.swap.toRingHom.comp shear
def tags:JetRow→+*JetRow:=Bivariate.swap.toRingHom.comp (mapRingHom zView)

private theorem shear_coeff (P:JetRow) (i:ℕ):(shear P).coeff i=P.coeff i*(Polynomial.X:Ordinate)^i:=by
  change (P.comp (C (Polynomial.X:Ordinate)*Polynomial.X)).coeff i=_
  rw [comp_C_mul_X_coeff]

private theorem joint_live {P:JetRow} (pn:P≠0):joint P≠0:=by
  apply (map_ne_zero_iff _ Bivariate.swap.injective).mpr
  intro eq;apply pn;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
  have c:=congrArg (fun q:JetRow=>q.coeff i) eq
  rw [shear_coeff,coeff_zero] at c
  exact (mul_eq_zero.mp c).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)

private theorem tag_live {P:JetRow} (pn:P≠0):tags P≠0:=
  (map_ne_zero_iff _ Bivariate.swap.injective).mpr ((map_ne_zero_iff _ (Polynomial.map_injective _ CurvatureSquares.zView_inj)).mpr pn)

theorem joint_coeff (P:JetRow) (i:ℕ) (hn:P.coeff i≠0):
    (P.coeff i).natDegree+i≤(joint P).natDegree:=by
  have h:=inner (shear P) i
  rwa [shear_coeff,natDegree_mul hn (pow_ne_zero _ Polynomial.X_ne_zero),natDegree_X_pow] at h

theorem tag_coeff (P:JetRow) (i:ℕ):(zView (P.coeff i)).natDegree≤(tags P).natDegree:=by
  change _≤(Bivariate.swap (P.map zView)).natDegree
  have h:=inner (P.map zView) i
  rw [coeff_map] at h;exact h

theorem bounds (A B:Ordinate) (Q:JetRow) (J l U v:ℕ)
    (hJ:(joint Q).natDegree≤J) (hl:Q.natDegree≤l) (hU:(tags Q).natDegree≤U)
    (aY:A.natDegree≤2) (bY:B.natDegree≤3) (atg:(zView A).natDegree≤v) (btg:(zView B).natDegree≤v):
    (cleared A B Q).natDegree≤J+2*l ∧ (zView (cleared A B Q)).natDegree≤U+l*v:=by
  constructor
  · apply natDegree_sum_le_of_forall_le;intro i hi
    by_cases dead:Q.coeff i=0
    · simp [dead]
    have room:=(joint_coeff Q i dead).trans hJ
    have fit:i≤Q.natDegree:=Nat.le_of_lt_succ (mem_range.mp hi)
    have bound:(Q.coeff i*B^i*A^(Q.natDegree-i)).natDegree≤(Q.coeff i).natDegree+i*3+(Q.natDegree-i)*2:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add_left (natDegree_pow_le.trans (Nat.mul_le_mul_left i bY)) _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left (Q.natDegree-i) aY)))
    exact bound.trans (by omega)
  · unfold cleared;rw [map_sum];apply natDegree_sum_le_of_forall_le;intro i hi
    rw [map_mul,map_mul,map_pow,map_pow]
    have c:= (tag_coeff Q i).trans hU
    have fit:i≤Q.natDegree:=Nat.le_of_lt_succ (mem_range.mp hi)
    have top:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add c (natDegree_pow_le.trans (Nat.mul_le_mul_left i btg))))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left (Q.natDegree-i) atg)))
    exact top.trans (by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le fit];gcongr)

/-- Strip the entire primitive native factor in the integral polynomial ring.
The extracted quotient keeps all three source caps. -/
theorem strip (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B)) (Q:JetRow) (qn:Q≠0):
    ∃ (m:ℕ) (D:JetRow),Q=(law A B)^m*D ∧ D≠0 ∧ ¬law A B∣D ∧
      m≤Q.natDegree ∧ D.natDegree≤Q.natDegree ∧ (joint D).natDegree≤(joint Q).natDegree ∧
      (tags D).natDegree≤(tags Q).natDegree ∧ cleared A B D≠0:=by
  let : UniqueFactorizationMonoid (CurvatureSquares.Bi L):=Polynomial.uniqueFactorizationMonoid (D:=L[X])
  let : UniqueFactorizationMonoid Ordinate:=Polynomial.uniqueFactorizationMonoid (D:=CurvatureSquares.Bi L)
  let : UniqueFactorizationMonoid JetRow:=Polynomial.uniqueFactorizationMonoid (D:=Ordinate)
  obtain ⟨D,eq,clean⟩:=(FiniteMultiplicity.of_prime_left ir.prime qn).exists_eq_pow_mul_and_not_dvd
  let m:=multiplicity (law A B) Q
  have dn:D≠0:=right_ne_zero_of_mul (eq ▸ qn)
  have dv:D∣Q:=eq ▸ dvd_mul_left D _
  have d:=congrArg Polynomial.natDegree eq
  rw [natDegree_mul (pow_ne_zero _ ir.ne_zero) dn,natDegree_pow,slope_one an,Nat.mul_one] at d
  exact ⟨m,D,eq,dn,clean,by dsimp [m];omega,natDegree_le_of_dvd dv qn,natDegree_le_of_dvd (map_dvd joint dv) (joint_live qn),
    natDegree_le_of_dvd (map_dvd tags dv) (tag_live qn),nonzero A B an ir clean⟩

/-- Remove the common content of the two ordinate coefficients. Any marked
word lost by this normalization already solves the single equation g = 0. -/
theorem primitive (A B:Ordinate) (an:A≠0):
    ∃ g a b:Ordinate,g≠0 ∧ a≠0 ∧ A=g*a ∧ B=g*b ∧ Irreducible (law a b) ∧
      (zView g).natDegree≤(zView A).natDegree ∧ g.natDegree≤A.natDegree ∧
      (zView a).natDegree≤(zView A).natDegree ∧ a.natDegree≤A.natDegree ∧
      (zView b).natDegree≤(zView B).natDegree ∧ b.natDegree≤B.natDegree:=by
  let : UniqueFactorizationMonoid (CurvatureSquares.Bi L):=Polynomial.uniqueFactorizationMonoid (D:=L[X])
  let : UniqueFactorizationMonoid Ordinate:=Polynomial.uniqueFactorizationMonoid (D:=CurvatureSquares.Bi L)
  let : NormalizedGCDMonoid Ordinate:=UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let g:=gcd A B
  obtain ⟨a,b,ea,eb,unit⟩:=extract_gcd A B
  change A=g*a at ea;change B=g*b at eb
  have gn:=left_ne_zero_of_mul (ea ▸ an)
  have ax:=right_ne_zero_of_mul (ea ▸ an)
  have cop:IsRelPrime a b:=fun _ ha hb=>isUnit_of_dvd_unit (dvd_gcd ha hb) unit
  have nl:Irreducible (law a b):=by
    rw [law,sub_eq_add_neg,←map_neg];exact irreducible_C_mul_X_add_C ax (fun c ha hb=>cop ha ((dvd_neg.mp hb)))
  have divg:g∣A:=⟨a,ea⟩
  have diva:a∣A:=ea ▸ dvd_mul_left ..
  have aw:zView A≠0:=(map_ne_zero_iff _ CurvatureSquares.zView_inj).mpr an
  refine ⟨g,a,b,gn,ax,ea,eb,nl,natDegree_le_of_dvd (map_dvd zView divg) aw,natDegree_le_of_dvd divg an,
    natDegree_le_of_dvd (map_dvd zView diva) aw,natDegree_le_of_dvd diva an,?_⟩
  by_cases zero:b=0
  · simp [zero]
  · have live:B≠0:=eb ▸ mul_ne_zero gn zero
    have divb:b∣B:=eb ▸ dvd_mul_left ..
    exact ⟨natDegree_le_of_dvd (map_dvd zView divb) ((map_ne_zero_iff _ CurvatureSquares.zView_inj).mpr live),natDegree_le_of_dvd divb live⟩

end
end Research6977.MixedCubicElimination

namespace Research6977.PrimitiveSlope
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 K1_14_2
open K1_14_3 (liftEquation)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6975.HighPoleChart Research6975.HighCommonFactor
open scoped Classical Polynomial
private abbrev j:=algebraMap L[X] FX
private def unitMap:FX→+*Jet:=Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C)
private theorem unit_coprime {R:Type*} [CommRing R] {a b:R} (h:IsUnit a):IsCoprime a b:=by
  obtain ⟨u,rfl⟩:=h;exact ⟨↑u⁻¹,0,by simp⟩

private theorem generic {A B:Law L} (ir:Irreducible (native A B)) (sl:(native A B).natDegree=1)
    :IsCoprime ((liftEquation A).map (algebraMap Seeds (FractionRing Seeds))) ((liftEquation B).map (algebraMap Seeds (FractionRing Seeds))):=by
  let _ :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let _ :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid
  let embed:=algebraMap Seeds (FractionRing Seeds)
  have inj:Function.Injective embed:=IsFractionRing.injective ..
  have nz:liftEquation A≠0:=by
    intro zero;have v:native A B=C (-(liftEquation B)):=by simp [native,zero]
    rw [v,natDegree_C] at sl;omega
  have no (f:Equation) (fi:Irreducible f) (fa:f∣liftEquation A):¬f∣liftEquation B:=by
    intro fb;apply fi.not_isUnit
    apply isPrimitive_iff_isUnit_of_C_dvd.mp (ir.isPrimitive (sl ▸ (by decide : 1≠0))) f
    change C f∣C (liftEquation A)*Polynomial.X-C (liftEquation B)
    exact dvd_sub (dvd_mul_of_dvd_left (_root_.map_dvd Polynomial.C fa) _) (_root_.map_dvd Polynomial.C fb)
  have check (f:Equation) (fn:f≠0) (dv:f∣liftEquation A):IsCoprime (f.map embed) ((liftEquation B).map embed):=by
    induction f using WfDvdMonoid.induction_on_irreducible with
    | zero=>contradiction
    | unit f unit=>exact unit_coprime (unit.map (mapRingHom embed))
    | mul q f n fi ih=>
      rw [Polynomial.map_mul];apply IsCoprime.mul_left _ (ih (right_ne_zero_of_mul fn) ((dvd_mul_left ..).trans dv))
      by_cases d:f.natDegree=0
      · have cc:f.coeff 0≠0:=fun z=>fi.ne_zero ((eq_C_of_natDegree_eq_zero d).trans (by rw [z,map_zero]))
        rw [eq_C_of_natDegree_eq_zero d,Polynomial.map_C]
        exact unit_coprime (((map_ne_zero_iff _ inj).mpr cc).isUnit.map C)
      · have primitive:=fi.isPrimitive d
        have fmi:Irreducible (f.map embed):=primitive.irreducible_iff_irreducible_map_fraction_map.mp fi
        exact fmi.coprime_iff_not_dvd.mpr
          (fun bad=>no f fi ((dvd_mul_right ..).trans dv) (primitive.dvd_of_fraction_map_dvd_fraction_map bad))
  exact check _ nz dvd_rfl

def testPoly (A B:Law L):RawSeed L:=if A.natDegree=0 then A.coeff 0 else A.resultant B

theorem testPoly_certificate (A B:Law L) (ir:Irreducible (native A B)) (sl:(native A B).natDegree=1)
    (an:A≠0) (ac:seedCap A 226) (bc:seedCap B 226) (ad:A.natDegree≤2) (bd:B.natDegree≤3):
    testPoly A B≠0 ∧ (testPoly A B).totalDegree≤1130:=by
  let k:=MvPolynomial.map j (σ:=Fin 2)
  have ki:Function.Injective k:=MvPolynomial.map_injective _ (IsFractionRing.injective ..)
  let φ:=algebraMap Seeds (FractionRing Seeds)
  have inj:Function.Injective φ:=IsFractionRing.injective ..
  let U:=testPoly A B
  have un:U≠0:=by
    unfold U testPoly;split_ifs with d
    · exact fun z=>an ((eq_C_of_natDegree_eq_zero d).trans (by rw [z,map_zero]))
    · have cp:=generic ir sl
      change IsCoprime ((A.map k).map φ) ((B.map k).map φ) at cp
      have res:=Polynomial.resultant_ne_zero _ _ cp
      have both:Function.Injective (φ.comp k):=inj.comp ki
      rw [Polynomial.map_map,Polynomial.map_map,natDegree_map_eq_of_injective both,natDegree_map_eq_of_injective both,
        resultant_map_map] at res;exact fun z=>res (z ▸ map_zero _)
  have uv:U.totalDegree≤1130:=by
    unfold U testPoly;split_ifs with d
    · exact (ac 0).trans (by decide)
    · rw [Polynomial.resultant,Matrix.det_apply'];apply MvPolynomial.totalDegree_finsetSum_le;intro π _
      have sg:((↑(↑(Equiv.Perm.sign π):ℤ):RawSeed L)).totalDegree=0:=by rw [←map_intCast (MvPolynomial.C:L[X]→+*RawSeed L),MvPolynomial.totalDegree_C]
      apply (MvPolynomial.totalDegree_mul ..).trans;rw [sg,zero_add]
      apply (MvPolynomial.totalDegree_finsetProd ..).trans
      have entry (i t:Fin (A.natDegree+B.natDegree)):(A.sylvester B A.natDegree B.natDegree i t).totalDegree≤226:=by
        refine Fin.addCases (fun h=>?_) (fun h=>?_) t <;> simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
          split <;> first | exact ac _ | exact bc _ | simp
      exact (sum_le_sum (fun v _=>entry (π v) v)).trans (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id];omega)
  exact ⟨un,uv⟩

end
end Research6977.PrimitiveSlope

namespace Research6977.MixedCubicNative
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1
open CurvatureSquares (Ordinate ordEval zView)
open Research6975.HighPoleChart (RawSeed Law seedCap seedAt atWord atCentre)
open Research6975.HighCommonFactor (native native_law)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)

open scoped Polynomial Classical

private abbrev j:=algebraMap L[X] FX
private def graph:RawSeed L→+*L[X][X]:=MvPolynomial.eval₂Hom C ![Polynomial.X,Polynomial.X^p]
def fold:Law L→+*Ordinate:=mapRingHom (Bivariate.swap.toRingHom.comp graph)
private theorem field_graph:(mapRingHom j).comp graph=(K1_14.frobeniusGraph (F:=FX) p).toRingHom.comp (MvPolynomial.map j):=by
  apply MvPolynomial.ringHom_ext
  · intro a;simp [graph,K1_14.frobeniusGraph]
  · intro i;fin_cases i <;> simp [graph,K1_14.frobeniusGraph]

private theorem live_graph {f:RawSeed L} (nz:f≠0) (low:f.degreeOf 0<p):graph f≠0:=by
  have mapped:MvPolynomial.map j f≠0:= (map_ne_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective ..))).mpr nz
  have ax:(MvPolynomial.map j f).degreeOf 0=f.degreeOf 0:=by
    unfold MvPolynomial.degreeOf;rw [MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
  have alive:=K1_14.frobeniusGraph_ne_zero p (by decide) _ mapped (ax ▸ low)
  intro zero;apply alive
  have eq:=RingHom.congr_fun field_graph f
  change (graph f).map j=_ at eq
  exact eq.symm.trans (by rw [zero,Polynomial.map_zero])

theorem ydegree (A:Law L) (size:seedCap A 226):(fold A).natDegree=A.natDegree:=by
  by_cases zero:A=0
  · simp [zero]
  apply le_antisymm natDegree_map_le
  apply le_natDegree_of_ne_zero
  change (A.map (Bivariate.swap.toRingHom.comp graph)).coeff A.natDegree≠0
  rw [coeff_map,coeff_natDegree];apply (map_ne_zero_iff _ Bivariate.swap.injective).mpr
  have low:=size A.natDegree;rw [coeff_natDegree] at low
  exact live_graph (leadingCoeff_ne_zero.mpr zero) (((MvPolynomial.degreeOf_le_totalDegree ..).trans low).trans_lt (by decide))

private theorem graph_width (q:RawSeed L) (u v:ℕ) (ax:q.degreeOf 0≤u) (ay:q.degreeOf 1≤v):
    (graph q).natDegree≤u+p*v:=by
  have eq:(graph q).map j=K1_14.frobeniusGraph p (MvPolynomial.map j q):=RingHom.congr_fun field_graph q
  have same (r:Fin 2):(MvPolynomial.map j q).degreeOf r=q.degreeOf r:=by
    unfold MvPolynomial.degreeOf;rw [MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
  have d:=congrArg Polynomial.natDegree eq
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective ..)] at d
  exact d.trans_le (K1_14.frobeniusGraph_degree p u v _ ((same 0).trans_le ax) ((same 1).trans_le ay))

private theorem swap_bound {R:Type} [CommRing R] (P:Polynomial (Polynomial R)) (n:ℕ)
    (cap:∀ i,(P.coeff i).natDegree≤n):(Bivariate.swap P).natDegree≤n:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro m large
  apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro i
  rw [coeff_zero,CurvatureSquares.coeff_swap];exact coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt large)

theorem width (A:Law L) (u v:ℕ) (ax:∀ i,(A.coeff i).degreeOf 0≤u) (ay:∀ i,(A.coeff i).degreeOf 1≤v):
    (zView (fold A)).natDegree≤u+p*v:=by
  change (Bivariate.swap ((A.map (Bivariate.swap.toRingHom.comp graph)).map Bivariate.swap.toRingHom)).natDegree≤_
  apply swap_bound;intro i;rw [coeff_map,coeff_map]
  change (Bivariate.swap (Bivariate.swap (graph (A.coeff i)))).natDegree≤_
  rw [Bivariate.swap_swap_apply];exact graph_width _ u v (ax i) (ay i)

theorem reads (A:Law L) (z:K) (S:L[X]):ordEval (algebraMap K L z) S (fold A)=atWord (seedPair z) S A:=by
  let t:=algebraMap K L z
  have zz:(mapRingHom (evalRingHom t)).comp (Bivariate.swap.toRingHom.comp graph)=seedAt (seedPair z):=by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [graph,seedAt,Bivariate.swap_C,Polynomial.map_map,show (evalRingHom t).comp Polynomial.C=RingHom.id L by apply RingHom.ext;intro r;exact eval_C]
    · intro i;fin_cases i <;> simp [graph,seedAt,seedPair,t,Bivariate.swap_Y]
  change (A.map (Bivariate.swap.toRingHom.comp graph)).eval₂ (mapRingHom (evalRingHom t)) S=_
  rw [eval₂_map,zz];rfl

private theorem coeffs {R:Type} [CommRing R] (a b:R):
    (C a*Polynomial.X-C b).coeff 1=a ∧ (C a*Polynomial.X-C b).coeff 0=-b:=by
  constructor
  · rw [Polynomial.coeff_sub,coeff_mul_X,coeff_C_zero,coeff_C_of_ne_zero (by decide : (1:ℕ)≠0),sub_zero]
  · rw [Polynomial.coeff_sub,coeff_mul_X_zero,coeff_C_zero,zero_sub]

/-- The measured second seed width survives passage from the actual cubic
to a tag polynomial in the integral physical ring. -/
theorem axes (G:Jet) (gn:G≠0) {A B:Law L} {c:FX} (cn:c≠0) (eq:native A B=C (C (MvPolynomial.C c))*G) (r:Fin 2):
    (∀ i,(A.coeff i).degreeOf r≤axis G r) ∧ (∀ i,(B.coeff i).degreeOf r≤axis G r):=by
  have scale:axis (C (C (MvPolynomial.C c)):Jet) r=0:=by
    apply Nat.eq_zero_of_le_zero;apply (axis_le ..).mpr
    intro a b;by_cases x:a=0 <;> by_cases y:b=0 <;> simp [x,y,coeff_C]
  have bound:axis (native A B) r=axis G r:=by
    rw [eq,axis_mul (show (C (C (MvPolynomial.C c)):Jet)≠0 by simpa using cn) gn,scale,zero_add]
  have ab (j' i:ℕ):(((native A B).coeff j').coeff i).degreeOf r≤axis G r:=(axis_le ..).mp bound.le j' i
  have degree (q:RawSeed L):(MvPolynomial.map j q).degreeOf r=q.degreeOf r:=by
    unfold MvPolynomial.degreeOf;rw [MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
  constructor <;> intro i
  · have v:=ab 1 i
    rw [show (native A B).coeff 1=K1_14_3.liftEquation A from (coeffs (K1_14_3.liftEquation A) (K1_14_3.liftEquation B)).1] at v
    simpa only [K1_14_3.liftEquation,coe_mapRingHom,coeff_map,degree] using v
  · have v:=ab 0 i
    rw [show (native A B).coeff 0= -K1_14_3.liftEquation B from (coeffs (K1_14_3.liftEquation A) (K1_14_3.liftEquation B)).2,Polynomial.coeff_neg,MvPolynomial.degreeOf_neg] at v
    simpa only [K1_14_3.liftEquation,coe_mapRingHom,coeff_map,degree] using v

private theorem common_y_zero (A B:Law L) (ir:Irreducible (native A B)) (slope:(native A B).natDegree=1)
    (an:A≠0) (ac:seedCap A 226) (bc:seedCap B 226) (ay:A.natDegree=2) (by_:B.natDegree≤3)
    (g:Ordinate) (ga:g∣fold A) (gb:g∣fold B):g.natDegree=0:=by
  let f:=Bivariate.swap.toRingHom.comp graph
  have ⟨rn,degree⟩:=PrimitiveSlope.testPoly_certificate A B ir slope an ac bc ay.le by_
  have pos:A.natDegree≠0:=by omega
  change (if A.natDegree=0 then A.coeff 0 else A.resultant B)≠0 at rn
  change (if A.natDegree=0 then A.coeff 0 else A.resultant B).totalDegree≤1130 at degree
  rw [ite_eq_right pos] at rn degree
  have result:f (A.resultant B)≠0:=(map_ne_zero_iff _ Bivariate.swap.injective).mpr
    (live_graph rn (((MvPolynomial.degreeOf_le_totalDegree ..).trans degree).trans_lt (by decide)))
  let ι:=algebraMap (CurvatureSquares.Bi L) (FractionRing (CurvatureSquares.Bi L))
  have ii:Function.Injective ι:=IsFractionRing.injective ..
  let ff:=ι.comp f
  have cop:IsCoprime (A.map ff) (B.map ff):=
    Polynomial.isCoprime_map_of_resultant_padded_ne_zero ff A B le_rfl le_rfl (Or.inl pos)
      ((map_ne_zero_iff _ ii).mpr result)
  change g∣A.map f at ga;change g∣B.map f at gb
  have da:=map_dvd (mapRingHom ι) ga;have db:=map_dvd (mapRingHom ι) gb
  change g.map ι∣(A.map f).map ι at da;change g.map ι∣(B.map f).map ι at db
  rw [Polynomial.map_map] at da db
  have unit:=cop.isUnit_of_dvd' da db
  exact (natDegree_map_eq_of_injective ii g).symm.trans (natDegree_eq_zero_of_isUnit unit)


open Research6966 PadeNativeQuotient
open K1_14_3 (SeedField)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open MixedCubicElimination (law)

abbrev tagWidth (G : Jet) : ℕ := 226 + p * axis G 1

structure NativeLaw (G : Jet) where
  A : Law L
  B : Law L
  A_live : A ≠ 0
  A_degree : A.natDegree ≤ 2
  B_degree : B.natDegree ≤ 3
  A_seed : seedCap A 226
  B_seed : seedCap B 226
  noVertical : ∀ x : L, atCentre x A ≠ 0 ∨ atCentre x B ≠ 0
  scale : FX
  scale_live : scale ≠ 0
  equation : native A B = C (C (MvPolynomial.C scale)) * G

/-- A primitive graph over the native seed field supplies an integral slope law. -/
theorem integral_with_seed (G : Jet) (sl : G.natDegree = 1)
    (jd : jetDegree G ≤ 3) {k : ℕ} (sd : seedDegree G ≤ k) (wide : k≤226) :
    ∃ src : NativeLaw G, seedCap src.A k ∧ seedCap src.B k := by
  obtain ⟨U,V,uc,vc,ud,vd,un,c,cn,rep⟩ := ClearedContact.scaled G sl 3 k jd sd
  obtain ⟨g,A,B,gn,ua,vb,prim⟩ := PrimitivePair.primitive U V un
  obtain ⟨ad,bd,ac,bc,_⟩ := PrimitivePair.transfer gn ua vb k uc vc
  have an : A ≠ 0 := fun n => un (ua.trans (by rw [n,mul_zero]))
  have jg : j g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr gn
  have scal : K1_14_3.liftEquation (PrimitivePair.scalar g) = C (MvPolynomial.C (j g)) := by
    simp [PrimitivePair.scalar,K1_14_3.liftEquation,j]
  let unitMap : FX →+* Jet := Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C)
  have rel : unitMap (j g) * native A B = unitMap c * G := by
    change _ = C (C (MvPolynomial.C c)) * G
    rw [←rep,ua,vb,native,native,map_mul,map_mul,scal]
    simp only [map_mul,scal,unitMap,RingHom.comp_apply]
    ring
  refine ⟨⟨A,B,an,ad.trans_le ud,bd.trans_le vd,(fun j=>(ac j).trans wide),(fun j=>(bc j).trans wide),prim,
    (j g)⁻¹*c,mul_ne_zero (inv_ne_zero jg) cn,?_⟩,ac,bc⟩
  change native A B = unitMap _ * G
  rw [map_mul,mul_assoc,←rel,←mul_assoc,←map_mul,inv_mul_cancel₀ jg,map_one,one_mul]

theorem integral (G : Jet) (sl : G.natDegree = 1)
    (jd : jetDegree G ≤ 3) (sd : seedDegree G ≤ 226) : Nonempty (NativeLaw G) := by
  obtain ⟨src,_,_⟩ := integral_with_seed G sl jd sd le_rfl
  exact ⟨src⟩

theorem integral_native {W : Pade.Row K1_14_3.SeedField} (N : Native W) (gp : W.primitive)
    (graph : W.graphDegree = 3) (sd : seedDegree N.poly ≤ 226) : Nonempty (NativeLaw N.poly) :=
  integral N.poly (NativeGraphMarks.slope_degree N gp)
    ((HelperWeightCap.native_degree N gp).le.trans graph.le) sd

theorem mark {G : Jet} (src : NativeLaw G) (z : K) (S : K[X]) (root : jetAt G z S = 0) :
    jetAt (native src.A src.B) z S = 0 := by
  change K1_14_3_2.markEval _ _ (native src.A src.B) = 0
  rw [src.equation,map_mul]
  exact mul_eq_zero_of_right _ root

def Data (T : Finset K) (s : K → K[X]) (tag : K → K) (v : ℕ)
    (A B : Ordinate) (bad : Finset K) : Prop :=
  A ≠ 0 ∧ A.natDegree = 2 ∧ B.natDegree ≤ 3 ∧
    (zView A).natDegree ≤ v ∧ (zView B).natDegree ≤ v ∧ Irreducible (law A B) ∧
    bad ⊆ T ∧ bad.card ≤ v ∧
    ∀ z ∈ T \ bad, ordEval (algebraMap K L (tag z)) (liftPoly (s z)) A * (liftPoly (s z)).derivative =
      ordEval (algebraMap K L (tag z)) (liftPoly (s z)) B

theorem folded {G : Jet} (src : NativeLaw G) (gi : Irreducible G) (gs : G.natDegree = 1)
    (two : src.A.natDegree = 2) (T : Finset K) (s : K → K[X]) (label : K → K)
    (injective : Function.Injective label) (root : ∀ z ∈ T, jetAt G (label z) (s z) = 0) :
    ∃ A B bad, Data T s label (tagWidth G) A B bad := by
  obtain ⟨A,B,an,_,by_,ac,bc,_,c,cn,eq⟩ := src
  change A.natDegree = 2 at two
  have dy : (fold A).natDegree = 2 := (ydegree A ac).trans two
  have fn : fold A ≠ 0 := by intro zero; rw [zero,natDegree_zero] at dy; omega
  have x := axes G gi.ne_zero cn eq 1
  have az := width A 226 (axis G 1) (fun i => (MvPolynomial.degreeOf_le_totalDegree ..).trans (ac i)) x.1
  have bz := width B 226 (axis G 1) (fun i => (MvPolynomial.degreeOf_le_totalDegree ..).trans (bc i)) x.2
  obtain ⟨g,a,b,gn,na,fa,fb,irr,gz,_,ua,_,ub,db⟩ := MixedCubicElimination.primitive (fold A) (fold B) fn
  have unit : IsUnit (C (C (MvPolynomial.C c)) : Jet) :=
    (((isUnit_iff_ne_zero.mpr cn).map MvPolynomial.C).map C).map C
  have nativeIr : Irreducible (native A B) := eq ▸ (irreducible_isUnit_mul unit).mpr gi
  have nativeSl : (native A B).natDegree = 1 := by
    rw [eq,natDegree_mul unit.ne_zero gi.ne_zero,natDegree_C,zero_add,gs]
  have gy := common_y_zero A B nativeIr nativeSl an ac bc two by_ g ⟨a,fa⟩ ⟨b,fb⟩
  have deg : a.natDegree = 2 := by simpa only [fa,natDegree_mul gn na,gy,zero_add] using dy
  let tag (z : K) : L := algebraMap K L (label z)
  let bad := T.filter fun z => ordEval (tag z) (liftPoly (s z)) g = 0
  let u := (g.coeff 0).leadingCoeff
  have const : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero gy
  have live : g.coeff 0 ≠ 0 := fun h => gn (const.trans (h ▸ map_zero _))
  have un : u ≠ 0 := leadingCoeff_ne_zero.mpr live
  have widthU : u.natDegree ≤ tagWidth G := by
    have inner := (CurvatureSquares.coeff_caps g 0).2
    have bound := CurvatureSquares.coeff_height (g.coeff 0) (g.coeff 0).natDegree
    rw [coeff_natDegree] at bound
    exact bound.trans (inner.trans (gz.trans az))
  have inj : Function.Injective tag := (algebraMap K L).injective.comp injective
  have count : bad.card ≤ u.natDegree := CurvatureSquares.root_count inj.injOn u un (fun z hz => by
    have h : ordEval (tag z) (liftPoly (s z)) g = 0 := (mem_filter.mp hz).2
    rw [const,ordEval,coe_eval₂RingHom,eval₂_C,coe_mapRingHom] at h
    have lead := congrArg (fun v : Polynomial L => v.coeff (g.coeff 0).natDegree) h
    simpa only [coeff_map,coeff_zero,coeff_natDegree,coe_evalRingHom,u] using lead)
  refine ⟨a,b,bad,na,deg,db.trans ((ydegree B bc).le.trans by_),ua.trans az,ub.trans bz,irr,
    filter_subset ..,count.trans widthU,?_⟩
  intro z hz
  obtain ⟨ht,ok⟩ := mem_sdiff.mp hz
  have ng : ordEval (tag z) (liftPoly (s z)) g ≠ 0 := fun h => ok (mem_filter.mpr ⟨ht,h⟩)
  have nativeRoot : jetAt (native A B) (label z) (s z) = 0 := by
    change K1_14_3_2.markEval _ _ (native A B) = 0
    rw [eq,map_mul]
    exact mul_eq_zero_of_right _ (root z ht)
  have solved := (native_law A B ..).mp nativeRoot
  rw [←reads,←reads,fa,fb,map_mul,map_mul,mul_assoc] at solved
  exact mul_left_cancel₀ ng solved

#print axioms integral_native
#print axioms folded

end
end Research6977.MixedCubicNative

end Merged_CP_CubicContactLaw

-- merge9 module CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
section Merged_CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
set_option Elab.async false

/- Transported from Checkpoint.CubicContactCompulsory. -/
section PackedOriginalSource


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
namespace Research6977.LineSource
open Polynomial LineBlocks
variable {k : Type} [Field k]

noncomputable def shift (w : k) : Raw k →ₗ[k] Raw k :=
  (taylor (C (C w) : Polynomial (Polynomial k))).restrictScalars k

end Research6977.LineSource

namespace Research6977.LineContact
noncomputable section
open Polynomial Finset LineBlocks LineRank LineSource
open scoped Polynomial Classical
variable {k : Type} [Field k]

private theorem shift_swap (P : Raw k) (r:k) :
    swap (shift r P)=(swap P).map ((taylorAlgHom (C r : k[X])).toRingHom) := by
  let f := (swap (k:=k)).comp (taylorAlgHom (C (C r) : Polynomial (Polynomial k))).toRingHom
  let g := (mapRingHom (taylorAlgHom (C r : k[X])).toRingHom).comp swap
  suffices eq : f=g from RingHom.congr_fun eq P
  apply Polynomial.ringHom_ext
  · intro h;simp [f,g,swap,Bivariate.swap_C,Polynomial.map_map]
    congr 1;apply RingHom.ext;intro a;simp
  · simp [f,g,swap,Bivariate.swap_Y,Bivariate.swap_C,taylor_X]

theorem node_read {J U m width} (x₀ w₀:k) (v:Coeffs k J U width)
    (readings:∀ (b:Fin m) (j:Fin (U+1)) (a:Fin (m-b.val)),observe (shift w₀ (row v)) ((Polynomial.X-C x₀)^(m-b.val)) b j a=0)
    (t:k) (S:k[X]) (hit:S.eval x₀=w₀):(Polynomial.X-C x₀)^m∣sample t S (row v):=by
  let D:=Polynomial.X-C x₀
  let P:=shift w₀ (row v)
  let read:=evalRingHom (C t : k[X])
  have sd : (swap P).natDegree≤U := by dsimp only [P];rw [shift_swap];exact natDegree_map_le.trans (row_caps v).2
  have line_dvd : D∣S-C w₀ := dvd_iff_isRoot.mpr (by simp [IsRoot,hit])
  have coeff_dvd (b : ℕ) (hb : b<m) : D^(m-b)∣read (P.coeff b) := by
    have all (j : ℕ) : D^(m-b)∣(P.coeff b).coeff j := by
      by_cases hj : j<U+1
      · apply of_readings _ _ ((monic_X_sub_C _).pow _) (m-b) (by simp)
        intro a
        exact readings ⟨b,hb⟩ ⟨j,hj⟩ a
      · rw [show (P.coeff b).coeff j=((swap P).coeff j).coeff b from (CurvatureSquares.coeff_swap ..).symm,
            coeff_eq_zero_of_natDegree_lt (sd.trans_lt (by omega : U < j)),coeff_zero];exact dvd_zero _
    obtain ⟨q,eq⟩ := (Polynomial.C_dvd_iff_dvd_coeff ..).mpr all
    rw [eq,map_mul];simp [read]
  have eq : sample t (S-C w₀) P=sample t S (row v) := by
    change ((taylor (C (C w₀)) (row v)).eval₂ read (S-C w₀))=_
    rw [taylor_apply,eval₂_comp];simp [read,sample]
  rw [←eq]
  change D^m∣P.eval₂ read (S-C w₀)
  rw [eval₂_eq_sum_range]
  apply Finset.dvd_sum
  intro j _
  by_cases hj:j<m
  · have hd:=mul_dvd_mul (coeff_dvd _ hj) (pow_dvd_pow_of_dvd line_dvd j)
    rwa [←pow_add,Nat.sub_add_cancel hj.le] at hd
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow D (by omega : m≤j)).trans (pow_dvd_pow_of_dvd line_dvd j)) _

end
end Research6977.LineContact

namespace Research6977.CompulsoryWords
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineSource LineContact AlternativeSource
open Lower6960
open scoped Polynomial Classical


/-- Integral ordinate pricing up to degree 63 on the actual 69.71 word. -/
theorem ordinate_price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : RetainedShortening.Word 179720 133399 w s T) (t : K → L) (inj : Function.Injective t)
    (Q : CurvatureSquares.Ordinate) (qn : Q ≠ 0) (n : ℕ) (lo : 3 ≤ n) (hi : n < 64)
    (deg : Q.natDegree ≤ n) (roots : ∀ z ∈ T, CurvatureSquares.ordEval (t z) (liftPoly (s z)) Q = 0) :
    T.card ≤ (Checkpoint.DirectionalPrice.rate n + (2*n-1)) * (CurvatureSquares.zView Q).natDegree + (n-1)*Q.natDegree := by
  apply LineTariff.priceOfMarked t inj Q qn n lo (hi.trans (by decide)) deg roots
  intro U sub H ir degree marks
  let W : RetainedShortening.Word 179720 133399 w s U :=
    ⟨words.distinct.mono sub, fun z hz => words.degree z (sub hz), fun z hz => words.hits z (sub hz)⟩
  exact Checkpoint.DirectionalPrice.factor W t inj ir n lo hi degree marks

abbrev sites:ℕ:=54000
abbrev tagWidth:ℕ:=489689093181
abbrev exceptions:ℕ:=226+p*20
abbrev charge:ℕ:=17397674102538474+sites*exceptions
private abbrev φ:=algebraMap K L
private def order (D:Finset I) (i:I):ℕ:=if i∈D then 63 else 38
private abbrev widths (r h e:ℕ) (j:Fin 64):ℕ:=38*179720+25*r+2*e*63-(131071+h)*j.val
private abbrev Source (r h e:ℕ):=Coeffs L 63 tagWidth (widths r h e)
private abbrev Input (r h e:ℕ):=Source r h e × ((i:Fin 2)→Layers L 63 tagWidth e (weight i))
private abbrev Code (D:Finset I):=(i:I)→(b:Fin (order D i))→Fin (tagWidth+1)→Fin (order D i-b.val)→L
private abbrev PoleRows (e:ℕ):=Fin 2→Fin 64→Fin (tagWidth+1)→Fin (e*63)→L
private abbrev Output (D:Finset I) (e:ℕ):=Code D × PoleRows e

private def conditions {h e:ℕ} (D:Finset I) (w:I→L) (bs:(i:Fin 2)→WeightedPole L e (weight i)):
    Input D.card h e →ₗ[L] Output D e where
  toFun v:=(fun i b t a=>observe (shift (w i) (row v.1)) ((Polynomial.X-C (nodeL i))^(order D i-b.val)) b.val t.val a.val,
    fun i y t a=>observe (row v.1-blockSum (bs i).E (bs i).eqn (v.2 i)) ((bs i).E^63) y t a)
  map_add' v w':=by
    apply Prod.ext
    · funext i b t a;simp only [Prod.fst_add,row_add,map_add,observe_add];rfl
    · funext i y t a;simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,row_add,block_add,observe_sub,observe_add];abel
  map_smul' s v:=by
    apply Prod.ext
    · funext i b t a;simp only [Prod.smul_fst,row_smul,map_smul,observe_smul];rfl
    · funext i y t a;simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,row_smul,block_smul,observe_sub,observe_smul,smul_sub];rfl

private theorem code_dim (D:Finset I) (size:D.card=sites):
    Module.finrank L (Code D)=((262144-sites)*741+sites*2016)*(tagWidth+1):=by
  simp only [Code,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  have inner (i:I):(∑ j:Fin (order D i),(tagWidth+1)*(order D i-j.val))=(tagWidth+1)*(if i∈D then 2016 else 741):=by
    rw [←mul_sum];congr 1;by_cases yes:i∈D
    · rw [show order D i=63 from ite_eq_left yes,ite_eq_left yes];exact (by decide +kernel : (∑ j:Fin 63,(63-j.val))=2016)
    · rw [show order D i=38 from ite_eq_right yes,ite_eq_right yes];exact (by decide +kernel : (∑ j:Fin 38,(38-j.val))=741)
  simp_rw [inner];rw [←mul_sum,sum_ite]
  simp only [sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin,size]
  norm_num [sites,tagWidth]

private theorem rank (D:Finset I) (size:D.card=sites) (h e:ℕ) (lo:2295≤h) (en:h≤e):
    Module.finrank L (Output D e)<Module.finrank L (Input D.card h e):=by
  have c:=code_dim D size
  have aux (i:Fin 2):(∑ j:Fin 63,(j.val+1)*((tagWidth-(63-j.val)*weight i+1)*e))=
      (if i=0 then 987213211811232 else 894143954861472)*e:=by
    simp_rw [←Nat.mul_assoc,←sum_mul];apply congrArg (·*e)
    fin_cases i <;> norm_num [Fin.sum_univ_succ, weight, tagWidth]
  let W:=38*179720+25*D.card+2*e*63
  have balance:64*W≤(∑ j:Fin 64,widths D.card h e j)+(131071+h)*2016:=by
    have sumj:(∑ j:Fin 64,j.val)=2016:=by decide +kernel
    rw [←sumj,mul_sum,←sum_add_distrib]
    calc _=∑ _j:Fin 64,W:=by simp
         _≤_:=sum_le_sum (fun i _=>by dsimp [widths,W];omega)
  have form:Module.finrank L (Input D.card h e)=(∑ j:Fin 64,widths D.card h e j)*(tagWidth+1)+
      (987213211811232+894143954861472)*e:=by
    simp only [Input,Source,Coeffs,Layers,Box,Module.finrank_prod,Module.finrank_pi_fintype,dimLT,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,aux,Fin.sum_univ_two]
    rw [←mul_sum,Nat.mul_comm (tagWidth+1),Nat.add_mul];rfl
  rw [form];simp only [Output,Module.finrank_prod,c,PoleRows,Module.finrank_pi_fintype,Module.finrank_self,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  dsimp [W] at balance;rw [size] at balance ⊢;unfold sites tagWidth at *;omega

private theorem source (D:Finset I) (size:D.card=sites) (h e:ℕ) (lo:2295≤h) (en:h≤e) (w:I→L)
    (bs:(i:Fin 2)→WeightedPole L e (weight i)):
    ∃ v:Input D.card h e,row v.1≠0 ∧ conditions D w bs v=0:=by
  let f:=conditions (h:=h) D w bs
  have ker:LinearMap.ker f≠⊥:=fun eq=>(rank D size h e lo en).not_ge
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq))
  obtain ⟨v,vm,vn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot ker
  have van:f v=0:=vm
  refine ⟨v,?_,van⟩;intro z
  have rest (i:Fin 2):v.2 i=0:=by
    apply residue_zero (show 63*weight i≤tagWidth by fin_cases i <;> decide) (bs i).E (bs i).eqn (bs i).monic (bs i).degree (bs i).regular
    funext y t a
    have eq:=congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd van) i) y) t) a
    change observe (row v.1-blockSum _ _ (v.2 i)) ((bs i).E^63) _ _ _=0 at eq
    simpa [z,observe,residue,Polynomial.neg_modByMonic] using eq
  exact vn (Prod.ext (row_zero _ z) (funext rest))

/-- Shared received coordinates, with a separate small exceptional set
at each coordinate, suffice on the entire family. -/
theorem count {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2295≤M.overhead) (hi:M.overhead≤2328)
    (D:Finset I) (size:D.card=sites)
    {v : ℕ} (rare:∀ i∈D,(T.filter fun z=>(F.scalar z).eval (node i)≠M.word i).card≤v):
    T.card≤17397674102538474+sites*v:=by
  let bad:=D.biUnion fun i=>T.filter fun z=>(F.scalar z).eval (node i)≠M.word i
  let V:=T\bad
  have bs:bad⊆T:=by intro z hz;obtain ⟨i,_,hz⟩:=mem_biUnion.mp hz;exact (mem_filter.mp hz).1
  have vs:V⊆T:=sdiff_subset
  have fee:bad.card≤sites*v:=(card_biUnion_le).trans ((sum_le_sum rare).trans (by rw [sum_const,nsmul_eq_mul,size];rfl))
  have hit {z:K} (hz:z∈V) {i:I} (hi:i∈D):(F.scalar z).eval (node i)=M.word i:=by
    by_contra no;exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨vs hz,no⟩⟩)
  obtain ⟨P,pn,py,pw,roots⟩:=MixedContact.ordinate_of_row M F V (vs.trans sub) (by omega) D 38 25 63 tagWidth (by
    intro blocks
    obtain ⟨v,live,van⟩:=source D size M.overhead.toNat M.E.natDegree (by omega) (by unfold P1.ModelAt.overhead;omega) (fun i=>φ (M.word i)) blocks
    refine ⟨v.1,live,?_,?_⟩
    · intro z hz i
      let U:=(F.mark z (sub (vs hz))).bad.support
      have one (yes:(F.scalar z).eval (node i)=M.word i):(Polynomial.X-C (nodeL i))^(order D i)∣
          sample (φ (M.label z)) (liftPoly (F.scalar z)) (row v.1):=by
        apply node_read _ (φ (M.word i)) v.1 _ _ _ ((Polynomial.eval_map_apply φ _).trans (congrArg φ yes))
        intro y t a;exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst van) i) y) t) a
      change (Polynomial.X-C (nodeL i))^((if i∈U then 38 else 0)+(if i∈D then 25 else 0))∣_
      by_cases di:i∈D
      · apply Dvd.dvd.trans _ (one (hit hz di));apply pow_dvd_pow
        rw [show order D i=63 from ite_eq_left di,ite_eq_left di];split <;> decide
      · by_cases ui:i∈U
        · simp only [ite_eq_left ui,ite_eq_right di,Nat.add_zero]
          simpa only [order,ite_eq_right di] using one ((F.mark z (sub (vs hz))).scalar_hits i ui)
        · simp [ui,di]
    · intro i t S pole;apply block_read (blocks i) v.1 (v.2 i) (by fin_cases i <;> decide) _ t S pole
      intro y j a;exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd van) i) y) j) a)
  let tag (z:K):=φ (M.label z)
  have inj:Function.Injective tag:=fun _ _ eq=>sub_left_inj.mp (φ.injective eq)
  have words:RetainedShortening.Word 179720 133399 M.word F.scalar V:=
    ⟨F.distinct.mono (vs.trans sub),fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2328 hi (sub (vs hz)),
      fun z hz=>let m:=F.mark z (sub (vs hz));⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have price:=ordinate_price words tag inj P pn 63 (by decide) (by decide) py roots
  have bill:V.card≤17397674102538474:=price.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ pw) (Nat.mul_le_mul_left _ py)).trans (by decide +kernel))
  have split:=card_sdiff_add_card_eq_card bs;change V.card+bad.card=T.card at split
  omega

#print axioms count
end
end Research6977.CompulsoryWords

end PackedOriginalSource

/- Transported from Checkpoint.CubicContactLinear. -/
section PackedOriginalSource


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Research6977.CubicLinearExit
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Research6975.HighPoleChart SingularRay
open LineBlocks LineRank LineContact LineSource AlternativeSource MixedContactSource
open scoped Polynomial Classical

private abbrev φ := algebraMap K L

def shape : MixedContactSource.Shape 1 :=
  ⟨⟨3,11,24,6000000000000,226*(p+1),by decide,by decide⟩,3,by decide,by decide,by decide⟩

abbrev price : ℕ := 30648000000000552
private theorem volume (J W d : ℕ) :
    (J+1)*W ≤ (∑ i:Fin (J+1), (W-d*i.val)) + d*(∑ i:Fin (J+1),i.val) := by
  rw [mul_sum,←sum_add_distrib]
  calc _ = ∑ _i:Fin (J+1), W := by simp
       _ ≤ _ := sum_le_sum (fun i _ => by omega)

private theorem rank {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ]
    (r h e : ℕ) (active : Finset κ) (size : Fintype.card ι=r) (other : Fintype.card κ+r=262144)
    (short : Fintype.card κ≤active.card+0) (lo : 2295≤h) (en : h≤e) :
    Module.finrank k (Outputs (shape) k ι κ e) <
      Module.finrank k (Inputs (shape) k ι κ active r h e) := by
  have act := card_le_univ active
  let cfg := shape
  let W := cfg.toShape.order*179720+cfg.extra*r+2*e*cfg.J
  have slots := volume cfg.J W (131071+h)
  change (cfg.J+1)*W ≤ (∑ i, width cfg r h e i) + _ at slots
  simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  simp only [W,cfg,shape,MixedContactSource.Shape.axis,ContactBasis.Shape.order,ContactBasis.Shape.top,order,
      Nat.reduceAdd,Fin.sum_univ_two,show weight 0=1 from rfl,show weight 1=2130706433 from rfl,
      show K1.p=2130706433 from rfl,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.cast_id,Nat.cast_ofNat,
      Nat.mul_zero,Nat.zero_mul,Nat.sub_zero,Nat.add_zero,Nat.zero_sub] at slots short ⊢
  simp only [←Nat.mul_assoc,←sum_mul,←mul_sum] at *
  have t0 : (∑ i:Fin 25, i.val)=300 := by decide +kernel
  have t1 : (∑ i:Fin 18, (24-(18-i.val+(3-i.val)+(3-i.val))+1)*(6000000000000-(3-i.val)*481539654084+1))=1593332286226755 := by decide +kernel
  have t2 : (∑ i:Fin 15, (24-(15-i.val)+1))=255 := by decide +kernel
  have t3 : (∑ i:Fin 24, (i.val+1)*(6000000000000-(24-i.val)+1))=1799999999997700 := by decide +kernel
  have t4 : (∑ i:Fin 24, (i.val+1)*(6000000000000-(24-i.val)*2130706433+1))=1794460163274500 := by decide +kernel
  simp only [t0,t1,t2,t3,t4] at slots ⊢
  omega
/-- A radial node still needing a count must have a genuinely quadratic
slope coefficient on its physical fibre. -/
def remaining {top u del} (M:P1.ModelAt top u del) (A B : Law L) : Finset I :=
  univ.filter fun i => ¬Usable A B (nodeL i) (φ (M.word i)) ∧ 1 < (atCentre (nodeL i) A).natDegree

private theorem count {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2295≤M.overhead) (hi:M.overhead≤2328) (A B:Law L)
    (sa:seedCap A 226) (sb:seedCap B 226) (ya:A.natDegree≤2) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0)
    (few:(remaining M A B).card≤0) : T.card≤price := by
  let cfg:=shape
  let J:=univ.filter fun i:I=> ¬Usable A B (nodeL i) (φ (M.word i)) ∧ (atCentre (nodeL i) A).natDegree≤1
  let O:=univ\J
  let active:Finset O:=univ.filter fun i=>Usable A B (nodeL i.val) (φ (M.word i.val))
  have atJ (i:J) := (mem_filter.mp i.property).2
  have delta : 226*(p+1)=cfg.axis := rfl
  have alts (i:J) := DeepFiber.vertical_alternates (extraY:=1) 226 (by decide) M F T A B i.val 1
    (atJ i).2 yb sb (prim _) (RadialTemplate.first (atJ i).1) (atJ i).1 law
  rw [delta] at alts
  choose G cancel miss using alts
  have usable (i:active) := (mem_filter.mp i.property).2
  have q : cfg.q=3 := rfl
  choose dir hit using fun i:active => MixedContact.direction_at cfg.toShape 226 (by decide)
    (by change 226+p*226≤cfg.axis;rw [←delta];decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (usable i).choose (usable i).choose_spec.1 (usable i).choose_spec.2
    ((SingularRay.bounds A B _ _ (usable i).choose 226 3 sa sb (by omega) yb).1.trans q.ge)
  have total:Fintype.card O+J.card=262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card≤262144 by simpa using card_le_univ J)
  have missed : (univ\active).image Subtype.val ⊆ remaining M A B := by
    intro i hi;obtain ⟨j,mem,rfl⟩:=mem_image.mp hi
    have bad : ¬Usable A B (nodeL j.val) (φ (M.word j.val)) := fun ok=>(mem_sdiff.mp mem).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
    exact mem_filter.mpr ⟨mem_univ _,bad,lt_of_not_ge (fun low=>(mem_sdiff.mp j.property).2 (mem_filter.mpr ⟨mem_univ _,bad,low⟩))⟩
  have num:=(card_le_card missed).trans few
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ _),card_univ] at num
  have enough:=rank (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active (Fintype.card_coe J) total
    (by omega) (by omega) (by unfold P1.ModelAt.overhead;omega)
  have fee:=MixedContact.of_local_nodes cfg (by decide) (by decide) M F T sub lo hi J
    G cancel miss active dir enough (fun i z hz ag=>hit i (M.label z) (liftPoly (F.scalar z))
    ((Polynomial.eval_map_apply φ _).trans (congrArg φ ag)) ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact fee.trans_eq (by decide)

theorem linear {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2295≤M.overhead) (hi:M.overhead≤2328) (A B:Law L)
    (sa:seedCap A 226) (sb:seedCap B 226) (ya:A.natDegree≤1) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤price := by
  apply count M F T sub lo hi A B sa sb (by omega) yb prim law
  have eq: remaining M A B=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>
    (not_lt_of_ge (natDegree_map_le.trans ya)) (mem_filter.mp hi).2.2)
  rw [eq,card_empty]

#print axioms linear
end
end Research6977.CubicLinearExit

end PackedOriginalSource

/- Transported from Checkpoint.CubicSmallLinear. -/
section PackedOriginalSource


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Research6977.CubicSmallLinear
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Research6975.HighPoleChart SingularRay
open Research6977
open LineBlocks LineRank LineContact LineSource AlternativeSource MixedContactSource
open scoped Polynomial Classical

private abbrev φ := algebraMap K L

def shape : MixedContactSource.Shape 1 :=
  ⟨⟨3,11,24,1250000000000,40*(p+1),by decide,by decide⟩,3,by decide,by decide,by decide⟩

abbrev price : ℕ := 6385000000000552
private theorem volume (J W d : ℕ) :
    (J+1)*W ≤ (∑ i:Fin (J+1), (W-d*i.val)) + d*(∑ i:Fin (J+1),i.val) := by
  rw [mul_sum,←sum_add_distrib]
  calc _ = ∑ _i:Fin (J+1), W := by simp
       _ ≤ _ := sum_le_sum (fun i _ => by omega)

private theorem rank {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ]
    (r h e : ℕ) (active : Finset κ) (size : Fintype.card ι=r) (other : Fintype.card κ+r=262144)
    (short : Fintype.card κ≤active.card+0) (lo : 2295≤h) (en : h≤e) :
    Module.finrank k (Outputs (shape) k ι κ e) <
      Module.finrank k (Inputs (shape) k ι κ active r h e) := by
  have act := card_le_univ active
  let cfg := shape
  let W := cfg.toShape.order*179720+cfg.extra*r+2*e*cfg.J
  have slots := volume cfg.J W (131071+h)
  change (cfg.J+1)*W ≤ (∑ i, width cfg r h e i) + _ at slots
  simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  simp only [W,cfg,shape,MixedContactSource.Shape.axis,ContactBasis.Shape.order,ContactBasis.Shape.top,order,
      Nat.reduceAdd,Fin.sum_univ_two,show weight 0=1 from rfl,show weight 1=2130706433 from rfl,
      show K1.p=2130706433 from rfl,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.cast_id,Nat.cast_ofNat,
      Nat.mul_zero,Nat.zero_mul,Nat.sub_zero,Nat.add_zero,Nat.zero_sub] at slots short ⊢
  simp only [←Nat.mul_assoc,←sum_mul,←mul_sum] at *
  have t0 : (∑ i:Fin 25, i.val)=300 := by decide +kernel
  have t1 : (∑ i:Fin 18, (24-(18-i.val+(3-i.val)+(3-i.val))+1)*(1250000000000-(3-i.val)*85228257360+1))=332215891367787 := by decide +kernel
  have t2 : (∑ i:Fin 15, (24-(15-i.val)+1))=255 := by decide +kernel
  have t3 : (∑ i:Fin 24, (i.val+1)*(1250000000000-(24-i.val)+1))=374999999997700 := by decide +kernel
  have t4 : (∑ i:Fin 24, (i.val+1)*(1250000000000-(24-i.val)*2130706433+1))=369460163274500 := by decide +kernel
  simp only [t0,t1,t2,t3,t4] at slots ⊢
  omega
/-- A radial node still needing a count must have a genuinely quadratic
slope coefficient on its physical fibre. -/
def remaining {top u del} (M:P1.ModelAt top u del) (A B : Law L) : Finset I :=
  univ.filter fun i => ¬Usable A B (nodeL i) (φ (M.word i)) ∧ 1 < (atCentre (nodeL i) A).natDegree

private theorem count {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2295≤M.overhead) (hi:M.overhead≤2328) (A B:Law L)
    (sa:seedCap A 40) (sb:seedCap B 40) (ya:A.natDegree≤2) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0)
    (few:(remaining M A B).card≤0) : T.card≤price := by
  let cfg:=shape
  let J:=univ.filter fun i:I=> ¬Usable A B (nodeL i) (φ (M.word i)) ∧ (atCentre (nodeL i) A).natDegree≤1
  let O:=univ\J
  let active:Finset O:=univ.filter fun i=>Usable A B (nodeL i.val) (φ (M.word i.val))
  have atJ (i:J) := (mem_filter.mp i.property).2
  have delta : 40*(p+1)=cfg.axis := rfl
  have alts (i:J) := DeepFiber.vertical_alternates (extraY:=1) 40 (by decide) M F T A B i.val 1
    (atJ i).2 yb sb (prim _) (RadialTemplate.first (atJ i).1) (atJ i).1 law
  rw [delta] at alts
  choose G cancel miss using alts
  have usable (i:active) := (mem_filter.mp i.property).2
  have q : cfg.q=3 := rfl
  choose dir hit using fun i:active => MixedContact.direction_at cfg.toShape 40 (by decide)
    (by change 40+p*40≤cfg.axis;rw [←delta];decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (usable i).choose (usable i).choose_spec.1 (usable i).choose_spec.2
    ((SingularRay.bounds A B _ _ (usable i).choose 40 3 sa sb (by omega) yb).1.trans q.ge)
  have total:Fintype.card O+J.card=262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card≤262144 by simpa using card_le_univ J)
  have missed : (univ\active).image Subtype.val ⊆ remaining M A B := by
    intro i hi;obtain ⟨j,mem,rfl⟩:=mem_image.mp hi
    have bad : ¬Usable A B (nodeL j.val) (φ (M.word j.val)) := fun ok=>(mem_sdiff.mp mem).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
    exact mem_filter.mpr ⟨mem_univ _,bad,lt_of_not_ge (fun low=>(mem_sdiff.mp j.property).2 (mem_filter.mpr ⟨mem_univ _,bad,low⟩))⟩
  have num:=(card_le_card missed).trans few
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ _),card_univ] at num
  have enough:=rank (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active (Fintype.card_coe J) total
    (by omega) (by omega) (by unfold P1.ModelAt.overhead;omega)
  have fee:=MixedContact.of_local_nodes cfg (by decide) (by decide) M F T sub lo hi J
    G cancel miss active dir enough (fun i z hz ag=>hit i (M.label z) (liftPoly (F.scalar z))
    ((Polynomial.eval_map_apply φ _).trans (congrArg φ ag)) ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact fee.trans_eq (by decide)

theorem linear {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2295≤M.overhead) (hi:M.overhead≤2328) (A B:Law L)
    (sa:seedCap A 40) (sb:seedCap B 40) (ya:A.natDegree≤1) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤price := by
  apply count M F T sub lo hi A B sa sb (by omega) yb prim law
  have eq: remaining M A B=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>
    (not_lt_of_ge (natDegree_map_le.trans ya)) (mem_filter.mp hi).2.2)
  rw [eq,card_empty]

#print axioms linear
end
end Research6977.CubicSmallLinear

end PackedOriginalSource

end Merged_CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
