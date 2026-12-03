import ProximityPrize.SubmissionLower.CP_CubicContactWindows
import ProximityPrize.SubmissionLower.CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Localization.AtPrime.Basic
set_option Elab.async false


section Port_TraceLineArithmetic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Research6977.TraceLineArithmetic
open Finset
abbrev rows:=layer 7

def pole (k:ℕ):ℕ:=
  ∑ q∈range 34,(751+(if k=1 then 33 else 40)-q)*rows k 34 q

theorem site_counts :
    (∑ q∈range 34,rows 1 24 q)=1868 ∧ pole 1=3004304 ∧ pole 2=6022162:=by decide +kernel

/-- Pair the opposite offsets +a and -a in the clipped triangular row.
For k≥2 the row count per unit of physical multiplicity is largest at two. -/
private theorem pair_bound (k x a:ℕ) (many:2≤k):
    2*((k*x+a)+(k*x-a))≤k*((2*x+a)+(2*x-a)):=by
  by_cases h:a≤2*x
  · have h':a≤k*x:=h.trans (Nat.mul_le_mul_right _ many)
    have s:=Nat.sub_add_cancel h;have t:=Nat.sub_add_cancel h'
    nlinarith
  · have cut:2*x-a=0:=Nat.sub_eq_zero_of_le (by omega)
    rw [cut,add_zero]
    by_cases h':a≤k*x
    · have z:=Nat.sub_add_cancel h';nlinarith [Nat.mul_le_mul_left k (show 2*x≤a by omega)]
    · rw [Nat.sub_eq_zero_of_le (by omega : k*x≤a),add_zero];nlinarith [Nat.mul_le_mul_right a many]

private theorem opposite (l k r q i:ℕ) (many:2≤k) (qr:q≤r) (iok:i≤min q l):
    let b:=min q l
    2*((k*r+b-(k*q+2*i))+(k*r+b-(k*q+2*(b-i))))≤
      k*((2*r+b-(2*q+2*i))+(2*r+b-(2*q+2*(b-i)))):=by
  intro b
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le qr
  rw [Nat.mul_add k q x,Nat.mul_add 2 q x]
  by_cases side:2*i≤b
  · have eq:b-2*i+2*i=b:=Nat.sub_add_cancel side
    have term (j:ℕ): j*q+j*x+b-(j*q+2*i)+(j*q+j*x+b-(j*q+2*(b-i)))=(j*x+(b-2*i))+(j*x-(b-2*i)):=by omega
    rw [term k,term 2];exact pair_bound k x (b-2*i) many
  · have eq:2*i-b+b=2*i:=Nat.sub_add_cancel (by omega)
    have term (j:ℕ): j*q+j*x+b-(j*q+2*i)+(j*q+j*x+b-(j*q+2*(b-i)))=(j*x+(2*i-b))+(j*x-(2*i-b)):=by omega
    rw [term k,term 2];exact pair_bound k x (2*i-b) many

theorem layer_bound (l k r q:ℕ) (many:2≤k):2*layer l k r q≤k*layer l 2 r q:=by
  by_cases low:q≤r
  swap
  · have monotone:layer l k r q≤layer l 2 r q:=by
      obtain ⟨x,e⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_ge low)
      apply sum_le_sum;intro i _;rw [e,Nat.mul_add,Nat.mul_add]
      have :=Nat.mul_le_mul_right x many;omega
    exact (Nat.mul_le_mul_left 2 monotone).trans (Nat.mul_le_mul_right _ many)
  let b:=min q l
  let f (k i:ℕ):=k*r+b-(k*q+2*i)
  have flip (k:ℕ):(∑ i∈range (b+1),f k (b-i))=∑ i∈range (b+1),f k i:=by
    exact sum_bij' (fun i _=>b-i) (fun i _=>b-i)
      (fun i hi=>mem_range.mpr (by omega)) (fun i hi=>mem_range.mpr (by omega))
      (fun i hi=>by have:=mem_range.mp hi;omega) (fun i hi=>by have:=mem_range.mp hi;omega) (fun _ _=>rfl)
  have h:=sum_le_sum (s:=range (b+1)) (f:=fun i=>2*(f k i+f k (b-i))) (g:=fun i=>k*(f 2 i+f 2 (b-i)))
    (fun i hi=>opposite l k r q i many low (by have:=mem_range.mp hi;change i≤b;omega))
  rw [←mul_sum,←mul_sum,sum_add_distrib,sum_add_distrib,flip,flip] at h
  change 2*(∑ i∈range (b+1),f k i)≤k*(∑ i∈range (b+1),f 2 i)
  simp only [Nat.mul_add] at h;omega

end Research6977.TraceLineArithmetic

end Port_TraceLineArithmetic

section Port_MixedCubicChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
namespace Research6977.MixedCubicChart
noncomputable section
open Polynomial K1 K1_14
open CurvatureSquares (Ordinate ordEval)
open MixedCubicElimination (JetRow)
open scoped Polynomial Classical

/-- Variables are supplied in tag, physical coordinate, ordinate, slope order. -/
def read {R:Type*} [CommRing R] (ι:L→+*R) (t x y v:R):JetRow→+*R:=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (eval₂RingHom ι t) x) y) v

private theorem post {A B C₁:Type*} [CommRing A] [CommRing B] [CommRing C₁]
    (f:A→+*B) (x:B) (g:B→+*C₁):
    g.comp (eval₂RingHom f x)=eval₂RingHom (g.comp f) (g x):=by
  apply RingHom.ext;intro P;exact Polynomial.hom_eval₂ ..

theorem natural {R S:Type*} [CommRing R] [CommRing S] (ι:L→+*R) (t x y v:R) (φ:R→+*S):
    φ.comp (read ι t x y v)=read (φ.comp ι) (φ t) (φ x) (φ y) (φ v):=by
  unfold read;simp only [post]

def word (t:L) (S:L[X]):JetRow→+*L[X]:=eval₂RingHom (ordEval t S) S.derivative

theorem read_word (t:L) (S:L[X]):read C (C t) Polynomial.X S S.derivative=word t S:=by
  have one:eval₂RingHom (Polynomial.C:L→+*L[X]) (C t)=Polynomial.C.comp (evalRingHom t):=by
    apply RingHom.ext;intro P
    exact (Polynomial.hom_eval₂ P (RingHom.id L) Polynomial.C t).symm
  unfold read word ordEval;rw [one]
  rfl


abbrev Aux (R:Type*) [CommRing R]:=MvPolynomial (Fin 2) R
private abbrev c {R:Type*} [CommRing R]:R→+*(Aux R)[X]:=Polynomial.C.comp MvPolynomial.C

/-- The free coordinates encode the residue quotient and its derivative;
the pole multiplicity is k. Ordinary hits and alternates use k = 1. -/
def chart {R:Type*} [CommRing R] (ι:L→+*R) (t:R) (x:L) (B:R[X]) (k:ℕ):JetRow→+*(Aux R)[X]:=
  let h:=(Polynomial.X:(Aux R)[X])
  let U:=C (MvPolynomial.X (0:Fin 2):Aux R)
  let V:=C (MvPolynomial.X (1:Fin 2):Aux R)
  read (c.comp ι) (c t) (h+c (ι x)) (B.map MvPolynomial.C+h^k*U)
    (B.derivative.map MvPolynomial.C+(k:(Aux R)[X])*h^(k-1)*U+h^k*V)

private def realize {R:Type*} [CommRing R] (φ:R→+*L) (U:L[X]):(Aux R)[X]→+*L[X]:=
  eval₂RingHom (MvPolynomial.eval₂Hom (Polynomial.C.comp φ) ![U,U.derivative]) Polynomial.X

private theorem realizes {R:Type*} [CommRing R] (φ:R→+*L) (U:L[X]) (b:R[X]):
    realize φ U (b.map MvPolynomial.C)=b.map φ:=by
  unfold realize;rw [coe_eval₂RingHom,eval₂_map]
  have sc:(MvPolynomial.eval₂Hom (Polynomial.C.comp φ) ![U,U.derivative]).comp MvPolynomial.C=Polynomial.C.comp φ:=by
    apply RingHom.ext;intro r;simp
  rw [sc];rfl

/-- Passing from generic contact to contact of a particular polynomial word
does not divide by the value of the native equation on that word. -/
theorem specialize {R:Type*} [CommRing R] (ι:L→+*R) (φ:R→+*L) (back:φ.comp ι=RingHom.id L)
    (t:R) (x:L) (B:R[X]) (k n:ℕ) (P:JetRow) (S:L[X])
    (res:Polynomial.X^k∣taylor x S-B.map φ) (hit:Polynomial.X^n∣chart ι t x B k P):
    (Polynomial.X-C x)^n∣word (φ t) S P:=by
  obtain ⟨U,eq⟩:=res
  have y:taylor x S=B.map φ+Polynomial.X^k*U:=by rw [←eq];abel
  have v:taylor x S.derivative=B.derivative.map φ+(k:L[X])*Polynomial.X^(k-1)*U+Polynomial.X^k*U.derivative:=by
    rw [taylor_derivative,y,derivative_add,derivative_mul,derivative_X_pow,derivative_map,show C (k:L)=(k:L[X]) from map_natCast _ _];ring
  let f:=realize φ U
  have fx:f Polynomial.X=Polynomial.X:=eval₂_X ..
  have fc (r:R):f (c r)=C (φ r):=by simp [f,realize,c]
  have cback:f.comp (c.comp ι)=Polynomial.C:=by ext1 a;change f (c (ι a))=_;rw [fc];exact congrArg Polynomial.C (RingHom.congr_fun back a)
  have tx:(taylorAlgHom x).toRingHom.comp Polynomial.C=Polynomial.C:=by ext1 a;exact taylor_C ..
  have free (i:Fin 2):f (C (MvPolynomial.X i))=(![U,U.derivative] : Fin 2 → Polynomial L) i:=by simp [f,realize]
  have comm:f.comp (chart ι t x B k)=(taylorAlgHom x).toRingHom.comp (word (φ t) S):=by
    rw [←read_word,chart,natural,natural,cback,tx]
    simp only [fx,fc,map_add,map_mul,map_pow,map_natCast,free,Matrix.cons_val_zero,Matrix.cons_val_one]
    have id:φ (ι x)=x:=RingHom.congr_fun back x
    rw [id,show f (B.map MvPolynomial.C)=B.map φ from realizes φ U B,
      show f (B.derivative.map MvPolynomial.C)=B.derivative.map φ from realizes φ U B.derivative]
    change _=read C (taylor x (C (φ t))) (taylor x Polynomial.X) (taylor x S) (taylor x S.derivative)
    simp only [taylor_C,taylor_X,y,v]
  have dv:=map_dvd f hit
  rw [map_pow,fx,show f (chart ι t x B k P)=taylor x (word (φ t) S P) from RingHom.congr_fun comm P] at dv
  have backDiv:=map_dvd (taylorAlgHom (-x)).toRingHom dv
  simpa [taylorAlgHom_apply,taylor_taylor,sub_eq_add_neg] using backDiv

/-- Native multiplicity is removed on the formal chart before a tag is
specialized, including when the specialized word solves the native law. -/
theorem strip_contact {R:Type*} [CommRing R] [IsDomain R] (ι:L→+*R) (φ:R→+*L) (back:φ.comp ι=RingHom.id L)
    (t:R) (x:L) (B:R[X]) (k n b j:ℕ) (G D:JetRow) (S:L[X])
    (res:Polynomial.X^k∣taylor x S-B.map φ)
    (native:¬Polynomial.X^(b+1)∣chart ι t x B k G)
    (hit:Polynomial.X^n∣chart ι t x B k (G^j*D)):
    (Polynomial.X-C x)^(n-j*b)∣word (φ t) S D:=by
  apply specialize ι φ back t x B k _ D S res
  let f:=chart ι t x B k
  have gn:f G≠0:=fun h=>native (h ▸ dvd_zero _)
  by_cases dz:f D=0
  · change _∣f D;rw [dz];exact dvd_zero _
  have g:(f G).rootMultiplicity 0≤b:=by
    by_contra! big;apply native
    simpa only [map_zero,sub_zero] using (le_rootMultiplicity_iff gn).mp (Nat.succ_le_of_lt big)
  have nz:(f G)^j*f D≠0:=mul_ne_zero (pow_ne_zero _ gn) dz
  change _∣f _ at hit;rw [map_mul,map_pow] at hit
  have h:n≤((f G)^j*f D).rootMultiplicity 0:=(le_rootMultiplicity_iff nz).mpr (by simpa only [map_zero,sub_zero] using hit)
  have pw (m:ℕ):((f G)^m).rootMultiplicity 0=m*(f G).rootMultiplicity 0:=by
    induction m with
    | zero=>simp
    | succ m ih=>rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ gn) gn),ih,Nat.succ_mul]
  rw [rootMultiplicity_mul nz,pw] at h
  have le:=Nat.mul_le_mul_left j g
  simpa only [map_zero,sub_zero] using (le_rootMultiplicity_iff dz).mp (show n-j*b≤(f D).rootMultiplicity 0 by omega)

#print axioms specialize
#print axioms strip_contact
end
end Research6977.MixedCubicChart

end Port_MixedCubicChart

section Port_MixedCubicWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Research6977.MixedCubicWeight
noncomputable section
open Finset Polynomial K1 K1_14
open MixedCubicElimination (JetRow)
open MixedCubicChart (word natural)
open scoped Polynomial Classical

private abbrev Vars:=MvPolynomial (Fin 4) L
abbrev coords (d:ℕ):Fin 4→ℕ:=![0,1,d,d-1]
def rep:JetRow→+*Vars:=MixedCubicChart.read MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
def height (d:ℕ) (P:JetRow):ℕ:=(rep P).weightedTotalDegree (coords d)

private theorem sampled (a:L→+*L[X]) (z:Fin 4 → Polynomial L) (P:JetRow):
    MvPolynomial.eval₂ a z (rep P)=MixedCubicChart.read a (z 0) (z 1) (z 2) (z 3) P:=by
  let f:=MvPolynomial.eval₂Hom a z
  have co:f.comp MvPolynomial.C=a:=by apply RingHom.ext;intro r;exact MvPolynomial.eval₂_C ..
  have comm:=natural MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) f
  simp only [co,show ∀ i:Fin 4,f (MvPolynomial.X i)=z i from fun i=>MvPolynomial.eval₂_X ..] at comm
  exact RingHom.congr_fun comm P

private abbrev constants:L→+*JetRow:=Polynomial.C.comp (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
private abbrev generators:Fin 4→JetRow:=![C (C (C (Polynomial.X:L[X]))), C (C (Polynomial.X:CurvatureSquares.Bi L)),
    C (Polynomial.X:CurvatureSquares.Ordinate),Polynomial.X]
def unpack:Vars→+*JetRow:=MvPolynomial.eval₂Hom constants generators

theorem unpack_rep (P:JetRow):unpack (rep P)=P:=by
  let a:=constants
  let z:=generators
  let f:=MvPolynomial.eval₂Hom a z
  have co:f.comp MvPolynomial.C=a:=by apply RingHom.ext;intro r;exact MvPolynomial.eval₂_C ..
  have comm:=natural MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) f
  simp only [co,show ∀ i:Fin 4,f (MvPolynomial.X i)=z i from fun i=>MvPolynomial.eval₂_X ..] at comm
  have fold {R:Type} [CommRing R] (h:R[X]→+*JetRow):
      eval₂RingHom (h.comp C) (h Polynomial.X)=h:=by
    apply Polynomial.ringHom_ext
    · intro r;exact eval₂_C ..
    · exact eval₂_X ..
  let f₁:CurvatureSquares.Bi L→+*JetRow:=Polynomial.C.comp Polynomial.C
  let f₀:L[X]→+*JetRow:=f₁.comp Polynomial.C
  have h₀:eval₂RingHom a (z 0)=f₀:=fold f₀
  have h₁:eval₂RingHom f₀ (z 1)=f₁:=fold f₁
  have h₂:eval₂RingHom f₁ (z 2)=Polynomial.C:=fold (Polynomial.C:CurvatureSquares.Ordinate→+*JetRow)
  have id:MixedCubicChart.read a (z 0) (z 1) (z 2) (z 3)=RingHom.id JetRow:=by
    unfold MixedCubicChart.read;rw [h₀,h₁,h₂];exact fold (RingHom.id JetRow)
  exact RingHom.congr_fun (comm.trans id) P

private theorem live {P:JetRow} (pn:P≠0):rep P≠0:=by
  intro zero;apply pn;rw [←unpack_rep P,zero,map_zero]

/-- The exponent of any nonzero physical coefficient contributes together
with both jet weights to the total degree of the same row. -/
theorem coefficient_height (P:JetRow) (d b y:ℕ) (nz:(P.coeff b).coeff y≠0):
    ((P.coeff b).coeff y).natDegree+d*y+(d-1)*b≤height d P:=by
  let n:=((P.coeff b).coeff y).natDegree
  have top:(((P.coeff b).coeff y).coeff n)≠0:=leadingCoeff_ne_zero.mpr nz
  have packed (m:Fin 4→₀ℕ) (r:L):unpack (MvPolynomial.monomial m r)=
      monomial (m 3) (monomial (m 2) (monomial (m 1) (monomial (m 0) r))):=by
    change MvPolynomial.eval₂ constants generators (MvPolynomial.monomial m r)=_
    rw [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
    rw [show generators 0=C (C (C (Polynomial.X:L[X]))) from rfl,
        show generators 1=C (C (Polynomial.X:CurvatureSquares.Bi L)) from rfl,
        show generators 2=C (Polynomial.X:CurvatureSquares.Ordinate) from rfl,
        show generators 3=(Polynomial.X:JetRow) from rfl]
    simp only [constants,
      RingHom.comp_apply,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    ring
  let Q:=rep P
  have eq:P=∑ m∈Q.support,monomial (m 3) (monomial (m 2) (monomial (m 1) (monomial (m 0) (Q.coeff m)))):=by
    conv_lhs=>rw [←unpack_rep P,MvPolynomial.as_sum (rep P),map_sum]
    apply sum_congr rfl;intro m _;exact packed ..
  rw [eq,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff] at top
  obtain ⟨m,hm,good⟩:=exists_ne_zero_of_sum_ne_zero top
  have vel:m 3=b:=by by_contra no;simp [coeff_monomial,Ne.symm no] at good
  have ord:m 2=y:=by by_contra no;simp [coeff_monomial,vel,Ne.symm no] at good
  have phys:m 1=n:=by by_contra no;simp [coeff_monomial,vel,ord,Ne.symm no] at good
  have bound:=MvPolynomial.le_weightedTotalDegree (coords d) hm
  have weigh:Finsupp.weight (coords d) m=n+d*y+(d-1)*b:=by
    rw [Finsupp.weight_apply,Finsupp.sum_fintype m (fun i c=>c • coords d i) (fun i=>zero_nsmul (coords d i)),Fin.sum_univ_four]
    simp [coords,vel,ord,phys,Nat.mul_comm,add_assoc]
  exact weigh ▸ bound

theorem product (d:ℕ) {G R:JetRow} (gn:G≠0) (rn:R≠0):
    height d (G*R)=height d G+height d R:=by
  unfold height;rw [map_mul,MvPolynomial.weightedTotalDegree_mul _ _ _ (live gn) (live rn)]

theorem strip_weight (d:ℕ) {G R Q:JetRow} (gn:G≠0) (rn:R≠0) (j:ℕ) (eq:Q=G^j*R):
    height d Q=j*height d G+height d R:=by
  rw [eq,product d (pow_ne_zero _ gn) rn]
  have pw (k:ℕ):height d (G^k)=k*height d G:=by
    induction k with
    | zero=>simp [height,MvPolynomial.weightedTotalDegree]
    | succ k ih=>rw [pow_succ,product d (pow_ne_zero _ gn) gn,ih,Nat.succ_mul]
  rw [pw]

private theorem eval_degree (P:Vars) (z:Fin 4 → Polynomial L) (w:Fin 4→ℕ) (cap:∀ i,(z i).natDegree≤w i):
    (MvPolynomial.eval₂ Polynomial.C z P).natDegree≤P.weightedTotalDegree w:=by
  let f:=MvPolynomial.eval₂Hom Polynomial.C z
  change (f P).natDegree≤_
  conv_lhs => rw [MvPolynomial.as_sum P,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  change (MvPolynomial.eval₂ Polynomial.C z (MvPolynomial.monomial m (P.coeff m))).natDegree≤_
  rw [MvPolynomial.eval₂_monomial]
  have bounds: (m.prod fun i n=>z i^n).natDegree≤Finsupp.weight w m:=by
    unfold Finsupp.prod
    apply (natDegree_prod_le ..).trans
    rw [Finsupp.weight_apply]
    apply sum_le_sum;intro i hi
    simpa only [nsmul_eq_mul,Nat.cast_id] using (natDegree_pow_le (p:=z i) (n:=m i)).trans (Nat.mul_le_mul_left (m i) (cap i))
  exact (natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact bounds)).trans (Finset.le_sup hm)

theorem at_word (t:L) (S:L[X]) (d:ℕ) (sd:S.natDegree≤d) (P:JetRow):
    (word t S P).natDegree≤height d P:=by
  let z:Fin 4 → Polynomial L:=![C t,Polynomial.X,S,S.derivative]
  have cap (i:Fin 4):(z i).natDegree≤coords d i:=by
    fin_cases i
    · exact (natDegree_C _).le
    · exact natDegree_X.le
    · exact sd
    · exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right sd _)
  have ev:=sampled Polynomial.C z P
  change _=MixedCubicChart.read Polynomial.C (C t) Polynomial.X S S.derivative P at ev
  rw [MixedCubicChart.read_word] at ev
  exact ev ▸ eval_degree (rep P) z _ cap

#print axioms strip_weight
#print axioms at_word
end
end Research6977.MixedCubicWeight

end Port_MixedCubicWeight

section Port_MixedCubicRestore

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace Research6977.MixedCubicRestore
noncomputable section
open Finset Polynomial K1 K1_14
open CurvatureSquares (Ordinate ordEval zView)
open scoped Polynomial Classical

def phys (f:L[X]):Ordinate:=C (f.map Polynomial.C)

theorem at_phys (f:L[X]) (t:L) (S:L[X]):ordEval t S (phys f)=f:=by
  change (eval₂RingHom _ S) (C _)=_
  rw [coe_eval₂RingHom,eval₂_C,coe_mapRingHom,Polynomial.map_map]
  have id:(evalRingHom t).comp Polynomial.C=RingHom.id L:=by apply RingHom.ext;intro x;exact eval_C
  rw [id,map_id]

theorem tag_phys (f:L[X]):zView (phys f)=C (C f):=by
  change Bivariate.swap ((C (f.map Polynomial.C)).map Bivariate.swap.toRingHom)=_
  rw [Polynomial.map_C];change Bivariate.swap (C (Bivariate.swap (f.map Polynomial.C)))=_
  rw [Bivariate.swap_map_C,Bivariate.swap_C,Polynomial.map_C]

/-- Clear the shortening locator at the actual ordinate degree. -/
def restore (P:Ordinate) (loc off:L[X]):Ordinate:=
  MixedCubicElimination.cleared (phys loc) (Polynomial.X-phys off) (P.map Polynomial.C)

private theorem form (P:Ordinate) (loc off:L[X]):restore P loc off =
    ∑ i∈range (P.natDegree+1),C (P.coeff i)*(Polynomial.X-phys off)^i*(phys loc)^(P.natDegree-i):=by
  unfold restore MixedCubicElimination.cleared
  rw [natDegree_map_eq_of_injective C_injective]
  simp only [coeff_map]

theorem degree (P:Ordinate) (loc off:L[X]):(restore P loc off).natDegree≤P.natDegree:=by
  rw [form];apply natDegree_sum_le_of_forall_le;intro i hi
  have o:(Polynomial.X-phys off).natDegree=1:=natDegree_X_sub_C _
  have l:(phys loc).natDegree=0:=natDegree_C _
  have bound:(C (P.coeff i)*(Polynomial.X-phys off)^i*(phys loc)^(P.natDegree-i)).natDegree≤0+i+(P.natDegree-i)*0:=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le (by rw [natDegree_pow,o,mul_one])))
      (by rw [natDegree_pow,l]))
  exact bound.trans (by have:=mem_range.mp hi;omega)

theorem width (P:Ordinate) (loc off:L[X]):(zView (restore P loc off)).natDegree≤(zView P).natDegree:=by
  have ordinate:(zView (Polynomial.X:Ordinate)).natDegree=0:=by
    change (Bivariate.swap (Polynomial.X.map Bivariate.swap.toRingHom)).natDegree=0
    rw [map_X,Bivariate.swap_Y,natDegree_C]
  have oz:(zView (Polynomial.X-phys off)).natDegree=0:=by
    rw [map_sub];exact Nat.eq_zero_of_le_zero (natDegree_sub_le _ _ |>.trans (by rw [ordinate,tag_phys,natDegree_C];decide))
  rw [form,map_sum];apply natDegree_sum_le_of_forall_le;intro i hi
  have c:(zView (C (P.coeff i))).natDegree≤(zView P).natDegree:=by
    change (Bivariate.swap ((C (P.coeff i)).map Bivariate.swap.toRingHom)).natDegree≤_
    rw [Polynomial.map_C,Bivariate.swap_C,natDegree_map_eq_of_injective C_injective]
    exact (CurvatureSquares.coeff_caps P i).2
  rw [map_mul,map_mul,map_pow,map_pow]
  apply natDegree_mul_le.trans;rw [natDegree_pow,tag_phys,natDegree_C,mul_zero,add_zero]
  apply natDegree_mul_le.trans;rw [natDegree_pow,oz,mul_zero,add_zero];exact c

theorem live (P:Ordinate) (pn:P≠0) (loc off:L[X]):restore P loc off≠0:=by
  intro no
  have top:=congrArg (fun h:Ordinate=>h.coeff P.natDegree) no
  rw [form,finsetSum_coeff,sum_eq_single P.natDegree] at top
  · let b:=Polynomial.X-C (off.map Polynomial.C)
    have plus:(b^P.natDegree).natDegree=P.natDegree:=by rw [natDegree_pow];simp [b]
    have m:b.Monic:=monic_X_sub_C _
    have lead: (b^P.natDegree).coeff P.natDegree=1:=by
      have c:=(m.pow P.natDegree).coeff_natDegree;rw [plus] at c;exact c
    simp only [Nat.sub_self,pow_zero,mul_one,coeff_C_mul,coeff_natDegree,coeff_zero] at top
    change P.leadingCoeff*(b^P.natDegree).coeff P.natDegree=0 at top
    rw [lead,mul_one] at top;exact leadingCoeff_ne_zero.mpr pn top
  · intro i hi ne
    have lt:i<P.natDegree:=by have:=mem_range.mp hi;omega
    apply coeff_eq_zero_of_natDegree_lt;apply lt_of_le_of_lt _ lt
    apply natDegree_mul_le.trans
    rw [natDegree_pow,show (phys loc).natDegree=0 from natDegree_C _,mul_zero,add_zero]
    have deg:(Polynomial.X-phys off).natDegree=1:=natDegree_X_sub_C _
    have power:((Polynomial.X-phys off)^i).natDegree=i:=by rw [natDegree_pow,deg,mul_one]
    exact natDegree_mul_le.trans (by rw [natDegree_C,power,zero_add])
  · simp

theorem mark (P:Ordinate) (loc off:L[X]) (t:L) (S R:L[X]) (short:S=off+loc*R)
    (root:ordEval t R P=0):ordEval t S (restore P loc off)=0:=by
  have rel:ordEval t S (phys loc)*R=ordEval t S (Polynomial.X-phys off):=by
    rw [map_sub,at_phys,at_phys,show ordEval t S Polynomial.X=S from eval₂_X ..,short];ring
  have eq:=MixedCubicElimination.evaluate (ordEval t S) (phys loc) (Polynomial.X-phys off) (P.map Polynomial.C) R rel
  have co:(ordEval t S).comp Polynomial.C=mapRingHom (evalRingHom t):=by apply RingHom.ext;intro a;exact eval₂_C ..
  change _=0
  rw [restore,eq,eval₂_map,co];change _*(ordEval t R P)=0;rw [root,mul_zero]

#print axioms live
#print axioms degree
#print axioms width
#print axioms mark
end
end Research6977.MixedCubicRestore

end Port_MixedCubicRestore

section Port_MixedCubicPole

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace Research6977.MixedCubicPole
noncomputable section
open Polynomial K1_14
open scoped Polynomial Classical

/-- This local coefficient ring permits exactly the tag denominators that
are regular at t. The linear source imposes its conditions before tag evaluation. -/
abbrev prime (t:L):Ideal L[X]:=RingHom.ker (evalRingHom t)
instance (t:L):(prime t).IsPrime:=RingHom.ker_isPrime _
abbrev Local (t:L):=Localization.AtPrime (prime t)
abbrev incl (t:L):L[X]→+*Local t:=algebraMap _ _
abbrev base (t:L):L→+*Local t:=(incl t).comp C
abbrev parameter (t:L):Local t:=incl t Polynomial.X

def atTag (t:L):Local t→+*L:=IsLocalization.lift (M:=(prime t).primeCompl) (g:=evalRingHom t)
  (fun u=>isUnit_iff_ne_zero.mpr (show (evalRingHom t) u.val≠0 from u.property))

@[simp] theorem at_incl (t:L) (q:L[X]):atTag t (incl t q)=q.eval t:=IsLocalization.lift_eq ..
theorem at_base (t:L):(atTag t).comp (base t)=RingHom.id L:=by
  apply RingHom.ext;intro r;change atTag t (incl t (C r))=_;rw [at_incl,eval_C];rfl
@[simp] theorem at_parameter (t:L):atTag t (parameter t)=t:=by rw [parameter,at_incl,eval_X]

theorem unit_of_live (t:L) (q:L[X]) (nz:q.eval t≠0):IsUnit (incl t q):=
  IsLocalization.map_units (Local t) (⟨q,nz⟩:(prime t).primeCompl)

theorem coprime_coordinate {R:Type*} [CommRing R] (D:R[X]) (unit:IsUnit (D.coeff 0)):
    IsCoprime D Polynomial.X:=by
  have zero:(D-C (D.coeff 0)).coeff 0=0:=by rw [coeff_sub,coeff_C_zero,sub_self]
  obtain ⟨V,eq⟩:=X_dvd_iff.mpr zero
  obtain ⟨u,hu⟩:=unit
  refine ⟨C (↑(u⁻¹):R),-C (↑(u⁻¹):R)*V,?_⟩
  have mult:C (↑(u⁻¹):R)*C (D.coeff 0)=1:=by rw [←hu,←C_mul,Units.inv_mul,map_one]
  rw [←mult];linear_combination C (↑(u⁻¹):R)*eq

/-- A single polynomial residue of arbitrary precision can be chosen
before evaluation at the marked word, including at repeated poles. -/
theorem representative (t:L) (N D:L[X][X]) (n:ℕ) (good:(D.coeff 0).eval t≠0):
    ∃ B:(Local t)[X],Polynomial.X^n∣D.map (incl t)*B-N.map (incl t) ∧
      ∀ (s:L[X]) (k:ℕ),k≤n → Polynomial.X^k∣D.map (evalRingHom t)*s-N.map (evalRingHom t) →
        Polynomial.X^k∣s-B.map (atTag t):=by
  have u:IsUnit ((D.map (incl t)).coeff 0):=by rw [coeff_map];exact unit_of_live t _ good
  obtain ⟨a,b,bez⟩:=(coprime_coordinate _ u).pow_right (n:=n)
  let B:=a*N.map (incl t)
  have rep:Polynomial.X^n∣D.map (incl t)*B-N.map (incl t):=by
    refine ⟨-(b*N.map (incl t)),?_⟩;dsimp [B];linear_combination (N.map (incl t))*bez
  refine ⟨B,rep,?_⟩;intro s k le res
  have smaller:Polynomial.X^k∣D.map (incl t)*B-N.map (incl t):=(pow_dvd_pow _ le).trans rep
  have spec:=map_dvd (mapRingHom (atTag t)) smaller
  have eq:(atTag t).comp (incl t)=evalRingHom t:=by apply RingHom.ext;exact at_incl t
  change (Polynomial.X^k).map (atTag t) ∣ (D.map (incl t)*B-N.map (incl t)).map (atTag t) at spec
  rw [Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,eq] at spec
  have diff:=dvd_sub res spec
  rw [sub_sub_sub_cancel_right,←mul_sub] at diff
  have ug:IsUnit ((D.map (evalRingHom t)).coeff 0):=by rw [coeff_map];exact good.isUnit
  exact (coprime_coordinate _ ug).symm.pow_left.dvd_of_dvd_mul_left diff

#print axioms representative
end
end Research6977.MixedCubicPole

end Port_MixedCubicPole

section Port_MixedCubicLedger

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace Research6977.MixedCubicLedger
noncomputable section
open Finset Polynomial K1 K1_14 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (JetRow law cleared joint tags)
open MixedCubicChart (word chart)
open MixedCubicPole (Local base atTag parameter)
open scoped Polynomial Classical

/-- Per-word local evidence can be either an interpolated contact on a free
jet chart or a direct fibre zero of the undivided row. -/
def Site (t:L) (S:L[X]) (Q G:JetRow) (x:L) (n b j:ℕ):Prop:=
  (∃ (k:ℕ) (B:(Local t)[X]),Polynomial.X^k∣taylor x S-B.map (atTag t) ∧
    ¬Polynomial.X^(b+1)∣chart (base t) (parameter t) x B k G ∧
    Polynomial.X^n∣chart (base t) (parameter t) x B k Q) ∨
  (j=0 ∧ (Polynomial.X-C x)^n∣word t S Q)

private theorem root_count {P:L[X]} (I:Finset L) (a:L→ℕ)
    (roots:∀ x∈I,(Polynomial.X-C x)^(a x)∣P) (too:P.natDegree<∑ x∈I,a x):P=0:=by
  by_contra live
  have div:(∏ x∈I,(Polynomial.X-C x)^(a x))∣P:=Finset.prod_dvd_of_isRelPrime
    (fun x _ y _ ne=>((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).pow ..).isRelPrime) roots
  have le:=natDegree_le_of_dvd div live
  rw [natDegree_prod _ _ (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))] at le
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at le
  omega

/-- The global zero test uses the actual quotient degree, after charging
the native multiplicity against each chart and the weighted physical degree. -/
theorem vanishes {d j:ℕ} {Q G D:JetRow} (gn:G≠0) (dn:D≠0) (eq:Q=G^j*D)
    (t:L) (S:L[X]) (sd:S.natDegree≤d) (I:Finset L) (order cost:L→ℕ)
    (localRows:∀ x∈I,Site t S Q G x (order x) (cost x) j)
    (budget:MixedCubicWeight.height d Q<j*MixedCubicWeight.height d G+
      ∑ x∈I,(order x-j*cost x)):word t S D=0:=by
  have deg:=MixedCubicWeight.at_word t S d sd D
  rw [MixedCubicWeight.strip_weight d gn dn j eq] at budget
  apply root_count I (fun x=>order x-j*cost x) _ (by omega)
  intro x hx
  rcases localRows x hx with ⟨k,B,res,cap,r⟩|⟨zero,root⟩
  · rw [eq] at r
    simpa only [MixedCubicPole.at_parameter] using
      MixedCubicChart.strip_contact (base t) (atTag t) (MixedCubicPole.at_base t) (parameter t) x B k _ _ j G D S res cap r
  · subst j;simp only [pow_zero,one_mul] at eq;simpa only [zero_mul,Nat.sub_zero,eq] using root

def Certified (d l:ℕ) (Q G:JetRow) (t:L) (S:L[X]):Prop:=
  ∀ j≤l,∃ (I:Finset L) (n b:L→ℕ),(∀ x∈I,Site t S Q G x (n x) (b x) j) ∧
    MixedCubicWeight.height d Q<j*MixedCubicWeight.height d G+∑ x∈I,(n x-j*b x)

/-- From an interpolating row with the local conditions and degree credit,
construct a nonzero ordinary equation on the original, unshortened words
and pay the degree-63 tariff. No vanishing of a quotient is assumed. -/
theorem count {w s T} (W:RetainedShortening.Word 179720 133399 w s T)
    (tag:K→L) (inj:Function.Injective tag) (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B))
    (Q:JetRow) (qn:Q≠0) (d J l U v:ℕ) (hJ:(joint Q).natDegree≤J) (hl:Q.natDegree≤l) (hU:(tags Q).natDegree≤U)
    (aY:A.natDegree≤2) (bY:B.natDegree≤3) (az:(zView A).natDegree≤v) (bz:(zView B).natDegree≤v)
    (lo:3≤J+2*l) (hi:J+2*l<64) (loc off:L[X]) (S:K → Polynomial L)
    (short:∀ z∈T,liftPoly (s z)=off+loc*S z) (size:∀ z∈T,(S z).natDegree≤d)
    (on:∀ z∈T,ordEval (tag z) (S z) A*(S z).derivative=ordEval (tag z) (S z) B)
    (src:∀ z∈T,Certified d l Q (law A B) (tag z) (S z)):
    T.card≤(Checkpoint.DirectionalPrice.rate (J+2*l)+(2*(J+2*l)-1))*(U+l*v)+(J+2*l-1)*(J+2*l):=by
  obtain ⟨j,D,factor,dn,_,ord,yd,wt,tt,nonzero⟩:=MixedCubicElimination.strip A B an ir Q qn
  let E:=cleared A B D
  have caps:=MixedCubicElimination.bounds A B D J l U v (wt.trans hJ) (yd.trans hl) (tt.trans hU) aY bY az bz
  let P:=MixedCubicRestore.restore E loc off
  have pn:P≠0:=MixedCubicRestore.live E nonzero loc off
  have py:P.natDegree≤J+2*l:=(MixedCubicRestore.degree ..).trans caps.1
  have pz:(zView P).natDegree≤U+l*v:=(MixedCubicRestore.width ..).trans caps.2
  have hits (z:K) (hz:z∈T):ordEval (tag z) (liftPoly (s z)) P=0:=by
    obtain ⟨I,n,b,localRows,cash⟩:=src z hz j (ord.trans hl)
    have root:=vanishes ir.ne_zero dn factor (tag z) (S z) (size z hz) I n b localRows cash
    have ev:=MixedCubicElimination.evaluate (ordEval (tag z) (S z)) A B D (S z).derivative (on z hz)
    change (ordEval _ _) E=_*word _ _ D at ev
    exact MixedCubicRestore.mark E loc off (tag z) _ _ (short z hz) (ev.trans (by rw [root,mul_zero]))
  exact (CompulsoryWords.ordinate_price W tag inj P pn _ lo hi py hits).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ pz) (Nat.mul_le_mul_left _ py))

#print axioms count
end
end Research6977.MixedCubicLedger

end Port_MixedCubicLedger

section Port_MixedCubicShorten

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicShorten
noncomputable section
open Finset Polynomial K1 K1_14 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicRestore (phys at_phys tag_phys)
open MixedCubicElimination (law JetRow)
open scoped Polynomial Classical

def aff (loc off:L[X]):Ordinate→+*Ordinate:=eval₂RingHom C (phys off+phys loc*Polynomial.X)
private theorem deg (P:Ordinate) (loc off:L[X]) (live:loc≠0):(aff loc off P).natDegree=P.natDegree:=by
  have alive:loc.map Polynomial.C≠0:=(map_ne_zero_iff (mapRingHom (Polynomial.C:L→+*L[X])) (Polynomial.map_injective _ C_injective)).mpr live
  change (P.comp (C (off.map Polynomial.C)+C (loc.map Polynomial.C)*Polynomial.X)).natDegree=_
  have d:(C (loc.map Polynomial.C)*Polynomial.X+C (off.map Polynomial.C)).natDegree=1:=
    natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X _ alive,natDegree_C];decide) |>.trans (natDegree_C_mul_X _ alive)
  rw [natDegree_comp,add_comm,d,mul_one]

private theorem tag_y:(zView (Polynomial.X:Ordinate)).natDegree=0:=by
  change (Bivariate.swap (Polynomial.X.map Bivariate.swap.toRingHom)).natDegree=0
  rw [map_X,Bivariate.swap_Y,natDegree_C]

private theorem tag_affine (loc off:L[X]):(zView (phys off+phys loc*Polynomial.X)).natDegree=0:=by
  rw [map_add,map_mul,tag_phys,tag_phys]
  exact Nat.eq_zero_of_le_zero (natDegree_add_le .. |>.trans (max_le (natDegree_C _).le
    (natDegree_mul_le.trans (by rw [natDegree_C,tag_y]))))

private theorem width (P:Ordinate) (loc off:L[X]):(zView (aff loc off P)).natDegree≤(zView P).natDegree:=by
  unfold aff;rw [coe_eval₂RingHom,eval₂_eq_sum_range,map_sum]
  apply natDegree_sum_le_of_forall_le;intro i _
  rw [map_mul,map_pow];apply natDegree_mul_le.trans;rw [natDegree_pow,tag_affine,mul_zero,add_zero]
  change (Bivariate.swap ((C (P.coeff i)).map Bivariate.swap.toRingHom)).natDegree≤_
  rw [Polynomial.map_C,Bivariate.swap_C,natDegree_map_eq_of_injective C_injective];exact (CurvatureSquares.coeff_caps P i).2

private theorem at_aff (P:Ordinate) (loc off:L[X]) (t:L) (S:L[X]):ordEval t S (aff loc off P)=ordEval t (off+loc*S) P:=by
  change (ordEval t S) (P.eval₂ C (phys off+phys loc*Polynomial.X))=_
  rw [Polynomial.hom_eval₂,map_add,map_mul,at_phys,at_phys,show ordEval t S Polynomial.X=S from eval₂_X ..]
  have comp:(ordEval t S).comp C=mapRingHom (evalRingHom t):=by apply RingHom.ext;intro r;exact eval₂_C ..
  rw [comp];rfl

abbrev slope (A:Ordinate) (loc off:L[X]):Ordinate:=phys loc*aff loc off A
abbrev rhs (A B:Ordinate) (loc off:L[X]):Ordinate:=
  aff loc off B-(phys off.derivative+phys loc.derivative*Polynomial.X)*aff loc off A

private theorem coef_coprime {A B:Ordinate} (an:A≠0) (ir:Irreducible (law A B)):
    let j:=algebraMap (CurvatureSquares.Bi L) (FractionRing (CurvatureSquares.Bi L))
    IsCoprime (A.map j) (B.map j):=by
  let : UniqueFactorizationMonoid (CurvatureSquares.Bi L):=Polynomial.uniqueFactorizationMonoid (D:=L[X])
  let : UniqueFactorizationMonoid Ordinate:=Polynomial.uniqueFactorizationMonoid (D:=CurvatureSquares.Bi L)
  let j:=algebraMap (CurvatureSquares.Bi L) (FractionRing (CurvatureSquares.Bi L))
  have inj:Function.Injective j:=IsFractionRing.injective ..
  have prim:(law A B).IsPrimitive:=ir.isPrimitive (MixedCubicElimination.slope_one an ▸ one_ne_zero)
  have unitC {T:Type} [CommRing T] {a b:T} (ua:IsUnit a):IsCoprime a b:=by
    obtain ⟨u,rfl⟩:=ua;exact ⟨↑(u⁻¹),0,by simp⟩
  have no (g:Ordinate) (gi:Irreducible g) (ga:g∣A) (gb:g∣B):False:=
    gi.not_isUnit (isPrimitive_iff_isUnit_of_C_dvd.mp prim g (dvd_sub (dvd_mul_of_dvd_left (_root_.map_dvd (Polynomial.C:Ordinate→+*JetRow) ga) _) (_root_.map_dvd (Polynomial.C:Ordinate→+*JetRow) gb)))
  have one (g:Ordinate) (gn:g≠0) (dv:g∣A):IsCoprime (g.map j) (B.map j):=by
    induction g using WfDvdMonoid.induction_on_irreducible with
    | zero=>contradiction
    | unit f u=>exact unitC (u.map (mapRingHom j))
    | mul f g live gi ih=>
      rw [Polynomial.map_mul]
      apply IsCoprime.mul_left _ (ih (right_ne_zero_of_mul gn) ((dvd_mul_left ..).trans dv))
      by_cases gc:g.natDegree=0
      · have nz:g.coeff 0≠0:=fun h=>gi.ne_zero ((eq_C_of_natDegree_eq_zero gc).trans (by rw [h,map_zero]))
        rw [eq_C_of_natDegree_eq_zero gc,Polynomial.map_C]
        exact unitC ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr nz)).map C)
      · have gp:=gi.isPrimitive gc
        exact (gp.irreducible_iff_irreducible_map_fraction_map.mp gi).coprime_iff_not_dvd.mpr
          (fun bad=>no g gi ((dvd_mul_right ..).trans dv) (gp.dvd_of_fraction_map_dvd_fraction_map bad))
  exact one A an dvd_rfl

private theorem divisor_degree {A B:Ordinate} (an:A≠0) (ir:Irreducible (law A B)) (loc off:L[X]) (ln:loc≠0)
    (g:Ordinate) (ga:g∣slope A loc off) (gb:g∣rhs A B loc off):g.natDegree=0:=by
  let j:=algebraMap (CurvatureSquares.Bi L) (FractionRing (CurvatureSquares.Bi L))
  have inj:Function.Injective j:=IsFractionRing.injective ..
  let φ:=mapRingHom j
  let p:=phys off+phys loc*Polynomial.X
  let shift:=eval₂RingHom Polynomial.C (φ p)
  have rel (Q:Ordinate):φ (aff loc off Q)=shift (φ Q):=by
    change (mapRingHom j) (Q.eval₂ C p)=(Q.map j).eval₂ C (φ p)
    rw [Polynomial.hom_eval₂,eval₂_map]
    congr 1;apply RingHom.ext;intro r;exact Polynomial.map_C ..
  have cp:= (coef_coprime an ir).map shift
  have dg:φ g∣φ (phys loc)*shift (φ A):=by simpa only [slope,map_mul,rel] using map_dvd φ ga
  have loc₀:loc.map Polynomial.C≠0:=(map_ne_zero_iff (mapRingHom (Polynomial.C:L→+*L[X])) (Polynomial.map_injective _ C_injective)).mpr ln
  have unit:IsUnit (φ (phys loc)):=by
    change IsUnit ((C (loc.map Polynomial.C)).map j)
    rw [Polynomial.map_C];exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr loc₀)).map C
  have a:φ g∣shift (φ A):=unit.dvd_mul_left.mp dg
  have rest:=map_dvd φ gb
  change φ g∣φ (_-_ * _) at rest
  rw [map_sub,map_mul,rel,rel] at rest
  have b:φ g∣shift (φ B):=by
    have h:=dvd_add rest (dvd_mul_of_dvd_right a (φ (phys off.derivative+phys loc.derivative*Polynomial.X)))
    rwa [sub_add_cancel] at h
  exact (natDegree_map_eq_of_injective inj g).symm.trans (natDegree_eq_zero_of_isUnit (cp.isUnit_of_dvd' a b))

/-- Shortening transports the differential law and preserves its quadratic
slope degree. The only additional exceptional tags annihilate its
ordinate-independent content. -/
theorem normalized_with_factors (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B)) (ay:A.natDegree=2) (by_:B.natDegree≤3)
    (v:ℕ) (az:(zView A).natDegree≤v) (bz:(zView B).natDegree≤v) (loc off:L[X]) (ln:loc≠0):
    ∃ g a b:Ordinate,g≠0 ∧ g.natDegree=0 ∧ (zView g).natDegree≤v ∧ a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧
      (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      slope A loc off=g*a ∧ rhs A B loc off=g*b ∧
      ∀ (t:L) (S:L[X]),ordEval t S g≠0 →
        ordEval t (off+loc*S) A*(off+loc*S).derivative=ordEval t (off+loc*S) B →
        ordEval t S a*S.derivative=ordEval t S b:=by
  have nz:phys loc≠0:=C_ne_zero.mpr ((map_ne_zero_iff (mapRingHom (Polynomial.C:L→+*L[X])) (Polynomial.map_injective _ C_injective)).mpr ln)
  have y:(aff loc off A).natDegree=2:=(deg A loc off ln).trans ay
  have alive:aff loc off A≠0:=fun h=>by rw [h,natDegree_zero] at y;omega
  have sy:(slope A loc off).natDegree=2:=by rw [slope,natDegree_mul nz alive,show (phys loc).natDegree=0 from natDegree_C _,zero_add,y]
  have sn:=mul_ne_zero nz alive
  have sz:(zView (slope A loc off)).natDegree≤v:=by
    rw [slope,map_mul,tag_phys];apply natDegree_mul_le.trans;rw [natDegree_C,zero_add];exact (width ..).trans az
  have rY:(rhs A B loc off).natDegree≤3:=by
    apply (natDegree_sub_le ..).trans;apply max_le ((deg B loc off ln).le.trans by_)
    apply natDegree_mul_le.trans;rw [y]
    have l:(phys off.derivative+phys loc.derivative*Polynomial.X).natDegree≤1:=(natDegree_add_le ..).trans
      (max_le (show (phys off.derivative).natDegree≤1 by change (C (off.derivative.map Polynomial.C)).natDegree≤1;rw [natDegree_C];decide) (natDegree_mul_le.trans (by rw [show (phys loc.derivative).natDegree=0 from natDegree_C _,natDegree_X])))
    omega
  have rZ:(zView (rhs A B loc off)).natDegree≤v:=by
    rw [rhs,map_sub,map_mul];apply (natDegree_sub_le ..).trans
    exact max_le ((width ..).trans bz) (natDegree_mul_le.trans (by rw [tag_affine,zero_add];exact (width ..).trans az))
  obtain ⟨g,a,b,gn,ax,eq₁,eq₂,air,gz,_,az',_,bz',by'⟩:=MixedCubicElimination.primitive _ _ sn
  have zero:=divisor_degree an ir loc off ln g ⟨a,eq₁⟩ ⟨b,eq₂⟩
  have ad:a.natDegree=2:=by simpa only [eq₁,natDegree_mul gn ax,zero,zero_add] using sy
  refine ⟨g,a,b,gn,zero,gz.trans sz,ax,ad,by'.trans rY,az'.trans sz,bz'.trans rZ,air,eq₁,eq₂,?_⟩
  intro t S good law₀
  have h:ordEval t S (slope A loc off)*S.derivative=ordEval t S (rhs A B loc off):=by
    simp only [slope,rhs,map_mul,map_add,map_sub,at_aff,at_phys,show ordEval t S Polynomial.X=S from eval₂_X ..]
    rw [derivative_add,derivative_mul] at law₀;linear_combination law₀
  change slope A loc off=g*a at eq₁;change rhs A B loc off=g*b at eq₂
  rw [eq₁,eq₂,map_mul,map_mul,mul_assoc] at h;exact mul_left_cancel₀ good h

theorem normalized (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B)) (ay:A.natDegree=2) (by_:B.natDegree≤3)
    (v:ℕ) (az:(zView A).natDegree≤v) (bz:(zView B).natDegree≤v) (loc off:L[X]) (ln:loc≠0):
    ∃ g a b:Ordinate,g≠0 ∧ g.natDegree=0 ∧ (zView g).natDegree≤v ∧ a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧
      (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      ∀ (t:L) (S:L[X]),ordEval t S g≠0 →
        ordEval t (off+loc*S) A*(off+loc*S).derivative=ordEval t (off+loc*S) B →
        ordEval t S a*S.derivative=ordEval t S b:=by
  obtain ⟨g,a,b,gn,gy,gz,na,dy,db,za,zb,ir',_,_,onLaw⟩ :=
    normalized_with_factors A B an ir ay by_ v az bz loc off ln
  exact ⟨g,a,b,gn,gy,gz,na,dy,db,za,zb,ir',onLaw⟩

#print axioms normalized
end
end Research6977.MixedCubicShorten

end Port_MixedCubicShorten

section Port_MixedCubicPrepare


namespace Research6977.MixedCubicNative
noncomputable section
open Finset K1 K1_14
open CurvatureSquares (Ordinate)
open scoped Classical

def OnCubic {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (G : Jet) : Finset K :=
  Γ.filter fun z => jetAt G (M.label z) (F.scalar z) = 0

def GraphData {top u del Γ} {M : P1.ModelAt top u del} (F : P1.FamilyAt 179720 M Γ)
    (G : Jet) (A B : Ordinate) (bad : Finset K) : Prop :=
  Data (OnCubic M F G) F.scalar M.label (tagWidth G) A B bad

end
end Research6977.MixedCubicNative
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
namespace Research6977.MixedCubicPrepare
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicNative (OnCubic GraphData)
open MixedCubicElimination (JetRow law)
open scoped Polynomial Classical
private abbrev φ:=algebraMap K L

def fibre (x:L):Ordinate→+*Polynomial (Polynomial L):=mapRingHom (evalRingHom (C x))
def compulsory (A B:Ordinate) (x w:L) (v:ℕ):Prop:=
  fibre x A=0 ∧ ∃ c:L[X],c≠0 ∧ c.natDegree≤v ∧ ∃ r:ℕ,0<r ∧ fibre x B=C c*(Polynomial.X-C (C w))^r

/-- A primitive integral slope law has a nonzero physical fibre at every
centre, also after the shortening normalization. -/
theorem fibre_live (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B)) (x:L):
    fibre x A≠0 ∨ fibre x B≠0:=by
  by_contra! zero
  let h:CurvatureSquares.Bi L:=Polynomial.X-C (C x)
  have divides (P:Ordinate) (van:fibre x P=0):C h∣P:=by
    apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro i
    apply dvd_iff_isRoot.mpr
    have z:=congrArg (fun f:Polynomial (Polynomial L)=>f.coeff i) van
    simpa only [fibre,coe_mapRingHom,coeff_map,coeff_zero,coe_evalRingHom,Polynomial.IsRoot] using z
  have prim: (law A B).IsPrimitive:=ir.isPrimitive (MixedCubicElimination.slope_one an ▸ one_ne_zero)
  have unit:IsUnit (C h:Ordinate):=isPrimitive_iff_isUnit_of_C_dvd.mp prim _ (dvd_sub
    (dvd_mul_of_dvd_left (_root_.map_dvd (Polynomial.C:Ordinate→+*JetRow) (divides A zero.1)) _)
    (_root_.map_dvd (Polynomial.C:Ordinate→+*JetRow) (divides B zero.2)))
  have deg:=natDegree_eq_zero_of_isUnit (isUnit_C.mp unit)
  change (Polynomial.X-C (C x)).natDegree=0 at deg
  rw [natDegree_X_sub_C] at deg;contradiction

theorem at_node (x t:L) (S:L[X]) (P:Ordinate):
    (ordEval t S P).eval x=(fibre x P).eval₂ (evalRingHom t) (S.eval x):=by
  change (evalRingHom x) (P.eval₂ (mapRingHom (evalRingHom t)) S)=
    (P.map (evalRingHom (C x))).eval₂ (evalRingHom t) (S.eval x)
  rw [Polynomial.hom_eval₂,eval₂_map]
  have swap:(evalRingHom x).comp (mapRingHom (evalRingHom t))=(evalRingHom t).comp (evalRingHom (C x)):=by
    apply Polynomial.ringHom_ext
    · intro q;simp
    · simp
  rw [swap];rfl

private theorem roots_of_content {T:Finset K} (tag:K→L) (inj:Function.Injective tag) (S:K → Polynomial L)
    (g:Ordinate) (nz:g≠0) (constant:g.natDegree=0):
    (T.filter fun z=>ordEval (tag z) (S z) g=0).card≤(zView g).natDegree:=by
  let q:=g.coeff 0
  have eq:g=C q:=eq_C_of_natDegree_eq_zero constant
  have qn:q≠0:=fun zero=>nz (eq.trans (zero ▸ map_zero _))
  apply (CurvatureSquares.root_count inj.injOn q.leadingCoeff (leadingCoeff_ne_zero.mpr qn) (fun z hz=>?_)).trans
    ((CurvatureSquares.coeff_height q q.natDegree).trans ((CurvatureSquares.coeff_caps g 0).2))
  have e:ordEval (tag z) (S z) g=0:=(mem_filter.mp hz).2
  rw [eq,ordEval,coe_eval₂RingHom,eval₂_C,coe_mapRingHom] at e
  have c:=congrArg (fun u:L[X]=>u.coeff q.natDegree) e
  simpa only [coeff_map,coeff_natDegree,coeff_zero,coe_evalRingHom] using c

/-- Count genuine misses at one compulsory fibre, before any sites are shortened. -/
theorem compulsory_misses {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (G:Jet)
    (A B:Ordinate) (bad:Finset K) (data:GraphData F G A B bad) (i:I)
    (site:compulsory A B (nodeL i) (φ (M.word i)) (MixedCubicNative.tagWidth G)):
    ((OnCubic M F G \ bad).filter fun z=>(liftPoly (F.scalar z)).eval (nodeL i)≠φ (M.word i)).card≤
      MixedCubicNative.tagWidth G:=by
  obtain ⟨_,_,_,_,_,_,_,_,on⟩:=data
  let tag (z:K):=φ (M.label z)
  have inject:Function.Injective tag:=φ.injective.comp (fun _ _ e=>sub_left_inj.mp e)
  obtain ⟨aa,c,cn,width,r,_,bb⟩:=site
  apply (CurvatureSquares.root_count inject.injOn c cn (fun z hz=>?_)).trans width
  obtain ⟨mem,miss⟩:=mem_filter.mp hz
  have eq:=congrArg (fun S:L[X]=>S.eval (nodeL i)) (on z mem)
  rw [eval_mul,at_node,aa,eval₂_zero,zero_mul,at_node,bb,eval₂_mul,eval₂_C,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C,
    coe_evalRingHom,eval_C] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr miss))

/-- Construct the shortened words and transport their actual native equation.
The exception count includes both normalizations and all compulsory sites. -/
theorem prepare_with_factors {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (G:Jet)
    (A B:Ordinate) (bad:Finset K) (data:GraphData F G A B bad) (C₀:Finset I)
    (small:C₀.card≤131071+M.overhead.toNat)
    (sites:∀ i∈C₀,compulsory A B (nodeL i) (φ (M.word i)) (MixedCubicNative.tagWidth G)):
    let v:=MixedCubicNative.tagWidth G
    ∃ (T:Finset K) (off loc:L[X]) (S:K → Polynomial L) (a b:Ordinate),T⊆OnCubic M F G ∧
      (OnCubic M F G).card≤T.card+(C₀.card+2)*v ∧ loc≠0 ∧ loc.natDegree=C₀.card ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+M.overhead.toNat-C₀.card) ∧
      a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧ (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      loc=FrobeniusLocator.locator nodeL C₀ ∧
      (∃ g:Ordinate,g.natDegree=0 ∧ MixedCubicShorten.slope A loc off=g*a ∧ MixedCubicShorten.rhs A B loc off=g*b) ∧
      ∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b:=by
  intro v
  obtain ⟨an,ay,by_,az,bz,ir,bs,bc,on⟩:=data
  let T₀:=OnCubic M F G
  let T₁:=T₀\bad
  let w (i:I):=φ (M.word i)
  let tag (z:K):=φ (M.label z)
  have inject:Function.Injective tag:=φ.injective.comp (fun _ _ e=>sub_left_inj.mp e)
  have nodes:Function.Injective nodeL:=φ.injective.comp node.injective
  let exc (i:I):=T₁.filter fun z=>(liftPoly (F.scalar z)).eval (nodeL i)≠w i
  have charge (i:I) (hi:i∈C₀):(exc i).card≤v:=
    compulsory_misses M F G A B bad ⟨an,ay,by_,az,bz,ir,bs,bc,on⟩ i (sites i hi)
  let lost:=C₀.biUnion exc
  have lostSub:lost⊆T₁:=by intro z mem;obtain ⟨i,_,hz⟩:=mem_biUnion.mp mem;exact (mem_filter.mp hz).1
  have fee:lost.card≤C₀.card*v:=card_biUnion_le.trans ((sum_le_sum charge).trans_eq (by simp))
  let U:=T₁\lost
  let loc:=FrobeniusLocator.locator nodeL C₀
  let off:=Lagrange.interpolate C₀ nodeL w
  have ln:loc≠0:=(FrobeniusLocator.locator_monic ..).ne_zero
  have ld:loc.natDegree=C₀.card:=FrobeniusLocator.locator_natDegree ..
  have od:off.natDegree≤C₀.card:=natDegree_le_of_degree_le ((Lagrange.degree_interpolate_lt w nodes.injOn).le)
  let S (z:K):=(liftPoly (F.scalar z)-off)/ₘloc
  have sub:U⊆Γ:=sdiff_subset.trans (sdiff_subset.trans (show T₀⊆Γ from filter_subset ..))
  have sht (z:K) (hz:z∈U):liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+M.overhead.toNat-C₀.card:=by
    have dv:loc∣liftPoly (F.scalar z)-off:=FrobeniusLocator.Strata.locator_dvd_of_eval_zero nodeL nodes C₀ _ (by
      intro i h
      have yes:(liftPoly (F.scalar z)).eval (nodeL i)=w i:=by
        by_contra no
        exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨(mem_sdiff.mp hz).1,no⟩⟩)
      rw [eval_sub,yes,Lagrange.eval_interpolate_at_node w nodes.injOn h,sub_self])
    have mon:=FrobeniusLocator.locator_monic nodeL C₀
    have zero: (liftPoly (F.scalar z)-off)%ₘloc=0:=(modByMonic_eq_zero_iff_dvd mon).mpr dv
    have eq:loc*S z=liftPoly (F.scalar z)-off:=by
      simpa only [zero,zero_add] using modByMonic_add_div (liftPoly (F.scalar z)-off) loc
    have old:(liftPoly (F.scalar z)).natDegree≤131071+M.overhead.toNat:=natDegree_map_le.trans
      (Research6975.PoleHeight.scalar_degree_at M F _ (by omega) (sub hz))
    refine ⟨by rw [eq];abel,?_⟩
    have lim:((liftPoly (F.scalar z))-off).natDegree≤131071+M.overhead.toNat:=natDegree_sub_le .. |>.trans (max_le old (od.trans small))
    by_cases sz:S z=0
    · rw [sz,natDegree_zero];omega
    · rw [←eq,natDegree_mul ln sz,ld] at lim;omega
  obtain ⟨g,a,b,gn,gy,gz,na,dy,db,za,zb,air,ea,eb,shortLaw⟩:=MixedCubicShorten.normalized_with_factors A B an ir ay by_ v az bz loc off ln
  let guard:=U.filter fun z=>ordEval (tag z) (S z) g=0
  have gd:guard.card≤v:=(roots_of_content (T:=U) tag inject S g gn gy).trans gz
  let T:=U\guard
  have tu:T⊆U:=sdiff_subset
  refine ⟨T,off,loc,S,a,b,tu.trans (sdiff_subset.trans sdiff_subset),?_,ln,ld,fun z h=>sht z (tu h),na,dy,db,za,zb,air,rfl,⟨g,gy,ea,eb⟩,?_⟩
  · have e₀:=card_sdiff_add_card_eq_card bs
    have e₁:=card_sdiff_add_card_eq_card lostSub
    have e₂:=card_sdiff_add_card_eq_card (show guard⊆U from filter_subset ..)
    change T₁.card+bad.card=T₀.card at e₀;change U.card+lost.card=T₁.card at e₁;change T.card+guard.card=U.card at e₂
    change bad.card≤v at bc;change T₀.card≤_;rw [Nat.add_mul];omega
  · intro z hz
    have h:=on z ((mem_sdiff.mp (tu hz)).1)
    rw [(sht z (tu hz)).1] at h
    exact shortLaw _ _ (fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨tu hz,zero⟩)) h

theorem prepare {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (G:Jet)
    (A B:Ordinate) (bad:Finset K) (data:GraphData F G A B bad) (C₀:Finset I)
    (small:C₀.card≤131071+M.overhead.toNat)
    (sites:∀ i∈C₀,compulsory A B (nodeL i) (φ (M.word i)) (MixedCubicNative.tagWidth G)):
    let v:=MixedCubicNative.tagWidth G
    ∃ (T:Finset K) (off loc:L[X]) (S:K → Polynomial L) (a b:Ordinate),T⊆OnCubic M F G ∧
      (OnCubic M F G).card≤T.card+(C₀.card+2)*v ∧ loc≠0 ∧ loc.natDegree=C₀.card ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+M.overhead.toNat-C₀.card) ∧
      a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧ (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      ∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b:=by
  obtain ⟨T,off,loc,S,a,b,sub,fee,ln,ld,words,na,dy,db,za,zb,ir,_,_,onLaw⟩ :=
    prepare_with_factors M F G A B bad data C₀ small sites
  exact ⟨T,off,loc,S,a,b,sub,fee,ln,ld,words,na,dy,db,za,zb,ir,onLaw⟩

#print axioms fibre_live
#print axioms prepare
end
end Research6977.MixedCubicPrepare

end Port_MixedCubicPrepare

section Port_MixedCubicReference

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicReference
noncomputable section
open Polynomial Finset K1 K1_14
open CurvatureSquares (Ordinate)
open MixedCubicElimination (law)
open scoped Classical Polynomial

/-- Specialize the ordinate derivative of the native slope coefficient
at a single tag shared by all words. -/
def reference (A:Ordinate) (t:L) (S:L[X]):L[X]:=
  (A.coeff 1).map (evalRingHom t)+C (2:L)*(A.coeff 2).map (evalRingHom t)*S

private theorem coeff_one (A B:Ordinate):(law A B).coeff 1=A:=by
  simp [law]

theorem top_weight (A B:Ordinate) (d:ℕ) (dp:0<d) (quad:A.natDegree=2):
    (A.coeff 2).natDegree+3*d-1≤MixedCubicWeight.height d (law A B):=by
  have live:A.coeff 2≠0:=by rw [←quad,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (fun z=>by simp [z] at quad)
  have eq:=MixedCubicWeight.coefficient_height (law A B) d 1 2 (by rw [coeff_one];exact live)
  rw [coeff_one] at eq;omega

theorem degree (A B:Ordinate) (t:L) (S:L[X]) (d:ℕ) (dp:0<d) (quad:A.natDegree=2) (sd:S.natDegree≤d):
    (reference A t S).natDegree+(2*d-1)≤MixedCubicWeight.height d (law A B):=by
  let W:=MixedCubicWeight.height d (law A B)
  have top:=(top_weight A B d dp quad)
  change _≤W at top
  have first:((A.coeff 1).map (evalRingHom t)).natDegree+(2*d-1)≤W:=by
    have dec:=natDegree_map_le (f:=evalRingHom t) (p:=A.coeff 1)
    by_cases zero:A.coeff 1=0
    · rw [zero,Polynomial.map_zero,natDegree_zero,zero_add];omega
    · have eq:=MixedCubicWeight.coefficient_height (law A B) d 1 1 (by rw [coeff_one];exact zero)
      rw [coeff_one] at eq;change _≤W at eq;omega
  have second:(C (2:L)*(A.coeff 2).map (evalRingHom t)*S).natDegree+(2*d-1)≤W:=by
    have hd:=(natDegree_C_mul_le (2:L) ((A.coeff 2).map (evalRingHom t))).trans (natDegree_map_le ..)
    have cap:=natDegree_mul_le (p:=C (2:L)*(A.coeff 2).map (evalRingHom t)) (q:=S)
    omega
  exact (Nat.add_le_add_right (natDegree_add_le ..) _).trans (by change max _ _ + _ ≤ W;omega)

/-- At a received hit of native order at least two, the coefficient of
the square of the free ordinate jet recovers A_Y at the code node. -/
theorem high_hit (A B:Ordinate) (quad:A.natDegree=2) (x w t:L) (S:L[X])
    (hit:S.eval x=w) (native:Polynomial.X^2∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 (law A B)):
    (reference A t S).eval x=0:=by
  let ψ : L[X][X]→+*L[X]:=eval₂RingHom (C.comp (evalRingHom t)) (Polynomial.X+C x)
  let F:=Polynomial L[X]
  let tagMap:L[X]→+*F:=C.comp (C.comp (evalRingHom t))
  let specialize:(MixedCubicChart.Aux L[X])[X]→+*F:=
    eval₂RingHom (MvPolynomial.eval₂Hom tagMap (![Polynomial.X,0]:Fin 2→F)) (C (Polynomial.X:L[X]))
  let shift:=(C (Polynomial.X:L[X]):F)*Polynomial.X
  let readY:Ordinate→+*F:=eval₂RingHom (C.comp ψ) (shift+C (C w))
  have scaled (P:Ordinate) (j:ℕ):(readY P).coeff j=(taylor (C w) (P.map ψ)).coeff j*(Polynomial.X:L[X])^j:=by
    have val:readY P=(taylor (C w) (P.map ψ)).comp shift:=by
      rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,comp,eval₂_map];rfl
    rw [val,show shift=C (Polynomial.X:L[X])*Polynomial.X from rfl,comp_C_mul_X_coeff]
  have eq (P:MixedCubicElimination.JetRow):
      specialize (MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 P)=P.eval₂ readY Polynomial.X:=by
    have hom:specialize.comp (MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1)=eval₂RingHom readY Polynomial.X:=by
      rw [MixedCubicChart.chart,MixedCubicChart.natural]
      unfold MixedCubicChart.read readY
      have tc:specialize.comp ((Polynomial.C.comp MvPolynomial.C).comp (Polynomial.C:L→+*L[X]))=tagMap.comp Polynomial.C:=by
        apply RingHom.ext;intro a;simp [specialize,tagMap]
      rw [tc]
      have lift:(eval₂RingHom (tagMap.comp Polynomial.C) (specialize ((Polynomial.C.comp MvPolynomial.C) (Polynomial.X:L[X]))))=tagMap:=by
        apply Polynomial.ringHom_ext
        · intro a;exact eval₂_C ..
        · simp [specialize,tagMap]
      rw [lift]
      have xx:(eval₂RingHom tagMap (specialize (Polynomial.X+(Polynomial.C.comp MvPolynomial.C) (C x))))=C.comp ψ :=by
        have tc₁ (r:L):tagMap (C r)=C (C r):=by change C (C ((C r).eval t))=_;rw [eval_C]
        have arg:specialize (Polynomial.X+(Polynomial.C.comp MvPolynomial.C) (C x))=C (Polynomial.X+C x):=by
          simp [specialize,tc₁]
        rw [arg];apply RingHom.ext;intro f
        exact (Polynomial.hom_eval₂ f (C.comp (evalRingHom t)) Polynomial.C (Polynomial.X+C x)).symm
      rw [xx]
      have tc₂ (r:L):tagMap (C r)=C (C r):=by change C (C ((C r).eval t))=_;rw [eval_C]
      simp [specialize,shift,tc₂]
      congr 2 <;> ring
    exact RingHom.congr_fun hom P
  have div:=map_dvd specialize native
  rw [map_pow,show specialize Polynomial.X=C (Polynomial.X:L[X]) from eval₂_X ..,eq] at div
  change C (Polynomial.X:L[X])^2∣(eval₂RingHom readY Polynomial.X) (law A B) at div
  rw [law,map_sub,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,eval₂_C,←C_pow] at div
  have proj:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp div 2
  rw [coeff_sub,coeff_mul_X,scaled,scaled,pow_one] at proj
  have low:=X_pow_dvd_iff.mp proj 1 (by decide)
  rw [coeff_sub,coeff_mul_X,coeff_mul_X_pow',if_neg (by decide : ¬2≤1),sub_zero,taylor_coeff_one] at low
  have exp:((A.map ψ).derivative).eval (C w)=ψ (A.coeff 1)+C (2:L)*ψ (A.coeff 2)*C w:=by
    have cap: (A.map ψ).natDegree≤2:=(natDegree_map_le ..).trans_eq quad
    have deg: (A.map ψ).derivative.natDegree<2:=by have h:=natDegree_derivative_le (A.map ψ);omega
    rw [eval_eq_sum_range' deg]
    simp [Finset.sum_range_succ,coeff_derivative,coeff_map,show C (2:L)=(2:L[X]) from map_ofNat ..];ring <;> simp
  rw [exp,coeff_add,coeff_mul_C,coeff_C_mul] at low
  have eval₀ (P:L[X][X]):(ψ P).coeff 0=(P.map (evalRingHom t)).eval x:=by
    rw [coeff_zero_eq_eval_zero]
    change ((eval₂RingHom (C.comp (evalRingHom t)) (Polynomial.X+C x) P).eval 0)=_
    have ident:(evalRingHom (0:L)).comp (C.comp (evalRingHom t))=evalRingHom t:=by
      apply RingHom.ext;intro f;exact eval_C ..
    change (evalRingHom (0:L)) (P.eval₂ (C.comp (evalRingHom t)) (Polynomial.X+C x))=_
    rw [Polynomial.hom_eval₂,ident];simp [eval_map]
  simp only [reference,eval_add,eval_mul,eval_C,hit,eval₀] at *
  exact low

theorem live_slice (P:L[X][X]) (live:P≠0):∃ t:L,P.map (evalRingHom t)≠0:=by
  have top:∃ t:L,P.leadingCoeff.eval t≠0:=by
    by_contra! zero
    exact (leadingCoeff_ne_zero.mpr live) (Polynomial.funext (fun t=>by rw [zero,eval_zero]))
  obtain ⟨t,tag⟩:=top
  refine ⟨t,?_⟩
  change P.map (evalRingHom t)≠0
  intro z;apply tag
  have eq:=congrArg (fun q:L[X]=>q.coeff P.natDegree) z
  simpa only [coeff_map,coeff_natDegree,coe_evalRingHom,coeff_zero] using eq

/-- For the actual quadratic native equation, at most one distinct shortened
word can evade the root count of the same fixed linear reference. -/
theorem count {α:Type*} (T:Finset α) (S:α → Polynomial L) (inj:Set.InjOn S (T:Set α))
    (A B:Ordinate) (d:ℕ) (dp:0<d) (quad:A.natDegree=2) (cap:∀ z∈T,(S z).natDegree≤d):
    ∃ (t:L) (exception:Finset α),exception⊆T ∧ exception.card≤1 ∧
      ∀ z∈T,z∉exception → ∀ I:Finset L,(∀ x∈I,(reference A t (S z)).eval x=0) →
        I.card+(2*d-1)≤MixedCubicWeight.height d (law A B):=by
  have live:A.coeff 2≠0:=by rw [←quad,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (fun z=>by simp [z] at quad)
  obtain ⟨t,mapped⟩:=live_slice (A.coeff 2) live
  have two:(2:L)≠0:=by exact_mod_cast (CharP.cast_eq_zero_iff L p 2).not.mpr (by decide)
  have nonzero:=mul_ne_zero (Polynomial.C_ne_zero.mpr two) mapped
  let exc:=T.filter fun z=>reference A t (S z)=0
  refine ⟨t,exc,filter_subset ..,Finset.card_le_one.mpr ?_,?_⟩
  · intro z hz z' hz'
    obtain ⟨m,e⟩:=mem_filter.mp hz;obtain ⟨m',e'⟩:=mem_filter.mp hz'
    apply inj m m';apply mul_left_cancel₀ nonzero
    exact add_left_cancel (show reference A t (S z)=reference A t (S z') from e.trans e'.symm)
  · intro z hz hgood I roots
    have nz:reference A t (S z)≠0:=fun e=>hgood (mem_filter.mpr ⟨hz,e⟩)
    have le:I.card≤(reference A t (S z)).natDegree:=Polynomial.card_le_degree_of_subset_roots (fun x hx=>(mem_roots nz).mpr (roots x hx))
    exact (Nat.add_le_add_right le _).trans (degree A B t (S z) d dp quad (cap z hz))

/-- Both sets of coordinates contribute to the same reference for each
word, including unchosen deep sites where the whole slope fibre vanishes. -/
theorem credit {α:Type*} (T:Finset α) (S:α → Polynomial L) (inj:Set.InjOn S (T:Set α))
    (A B:Ordinate) (d:ℕ) (dp:0<d) (quad:A.natDegree=2) (cap:∀ z∈T,(S z).natDegree≤d):
    ∃ exc:Finset α,exc⊆T ∧ exc.card≤1 ∧ ∀ z∈T,z∉exc → ∀ (I D:Finset L),Disjoint I D →
      (∀ x∈I,Polynomial.X^2∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C ((S z).eval x))) 1 (law A B)) →
      (∀ x∈D,A.map (evalRingHom (C x))=0) →
      I.card+D.card+(2*d-1)≤MixedCubicWeight.height d (law A B):=by
  obtain ⟨t,exc,sub,one,ref⟩:=count T S inj A B d dp quad cap
  refine ⟨exc,sub,one,?_⟩;intro z hz regular I D disjoint hi deep
  rw [←Finset.card_union_of_disjoint disjoint];apply ref z hz regular
  intro x hx;rcases mem_union.mp hx with h|h
  · exact high_hit A B quad x _ t (S z) rfl (hi x h)
  · have van (j:ℕ):((A.coeff j).map (evalRingHom t)).eval x=0:=by
      have eq:=congrArg (fun P:Polynomial L[X]=>P.coeff j) (deep x h)
      rw [coeff_map,coeff_zero] at eq
      have comm:=Polynomial.hom_eval₂ (A.coeff j) (RingHom.id L[X]) (evalRingHom t) (C x)
      simp only [eval₂_id,RingHom.comp_id,coe_evalRingHom,eval_C] at comm
      change (A.coeff j).eval (C x)=0 at eq
      rw [eval_map,←comm,eq,eval_zero]
    simp only [reference,eval_add,eval_mul,van,zero_mul,mul_zero,add_zero]

#print axioms credit
#print axioms degree
#print axioms count
end
end Research6977.MixedCubicReference

end Port_MixedCubicReference

section Port_MixedCubicPoleCredit

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicPoleCredit
noncomputable section
open Polynomial Finset K1_14
open MixedCubicElimination (law JetRow)
open CurvatureSquares (Ordinate)
open scoped Classical Polynomial BigOperators

private theorem projections {R:Type} [CommRing R] (ι:L→+*R) (t:R) (x:L) (b:R[X]) (A B:Ordinate)
    (k n:ℕ) (cut:Polynomial.X^n∣MixedCubicChart.chart ι t x b k (law A B)):
    let F:=Polynomial R[X]
    let h:=(Polynomial.X:R[X])
    let tagMap:=eval₂RingHom ι t
    let ψ:CurvatureSquares.Bi L→+*R[X]:=(taylorAlgHom (ι x)).toRingHom.comp (mapRingHom tagMap)
    let sh:=C (h^k)*(Polynomial.X:F)
    let readY:Ordinate→+*F:=eval₂RingHom (C.comp ψ) (C b+sh)
    let speed:=C b.derivative+(k:F)*C (h^(k-1))*Polynomial.X
    ∀ v:F,C (h^n)∣readY A*(speed+C (h^k)*v)-readY B:=by
  let F:=Polynomial R[X]
  let h:=(Polynomial.X:R[X])
  let tagMap:L[X]→+*R:=eval₂RingHom ι t
  let ψ:CurvatureSquares.Bi L→+*R[X]:=(taylorAlgHom (ι x)).toRingHom.comp (mapRingHom tagMap)
  let sh:=C (h^k)*(Polynomial.X:F)
  let readY:Ordinate→+*F:=eval₂RingHom (C.comp ψ) (C b+sh)
  let scalar:R→+*F:=C.comp C
  let probe (v:F):(MixedCubicChart.Aux R)[X]→+*F:=eval₂RingHom (MvPolynomial.eval₂Hom scalar (![Polynomial.X,v]:Fin 2→F)) (C h)
  let speed:=C b.derivative+(k:F)*C (h^(k-1))*Polynomial.X
  have proj (v:F):C (h^n)∣readY A*(speed+C (h^k)*v)-readY B:=by
    let f:=probe v
    have fc (r:R):f (C (MvPolynomial.C r))=scalar r:=by simp [f,probe]
    have px:f Polynomial.X=C h:=eval₂_X ..
    have pu:f (C (MvPolynomial.X (0:Fin 2)))=Polynomial.X:=by simp [f,probe]
    have pv:f (C (MvPolynomial.X (1:Fin 2)))=v:=by simp [f,probe]
    have pb (P:R[X]):f (P.map MvPolynomial.C)=C P:=by
      change (P.map MvPolynomial.C).eval₂ (MvPolynomial.eval₂Hom scalar ![Polynomial.X,v]) (C h)=_
      rw [eval₂_map]
      have eq:(MvPolynomial.eval₂Hom scalar ![Polynomial.X,v]).comp MvPolynomial.C=scalar:=by apply RingHom.ext;intro a;simp
      rw [eq];change P.eval₂ (C.comp C) (C Polynomial.X)=_
      simpa only [eval₂_C_X,RingHom.comp_id] using (Polynomial.hom_eval₂ P (Polynomial.C:R→+*R[X]) (Polynomial.C:R[X]→+*F) Polynomial.X).symm
    have ct:f.comp ((Polynomial.C.comp MvPolynomial.C).comp ι)=scalar.comp ι:=by
      apply RingHom.ext;intro a;exact fc (ι a)
    have label:eval₂RingHom (scalar.comp ι) (scalar t)=scalar.comp tagMap:=by
      apply RingHom.ext;intro g;exact (Polynomial.hom_eval₂ g ι scalar t).symm
    have physical:eval₂RingHom (scalar.comp tagMap) (C h+scalar (ι x))=C.comp ψ:=by
      apply Polynomial.ringHom_ext
      · intro a;rw [coe_eval₂RingHom,eval₂_C]
        change C (C (tagMap a))=C (taylor (ι x) ((C a).map tagMap))
        rw [map_C,taylor_C]
      · rw [coe_eval₂RingHom,eval₂_X]
        change C Polynomial.X+C (C (ι x))=C (taylor (ι x) (Polynomial.X.map tagMap))
        rw [map_X,taylor_X,C_add]
    have source:=MixedCubicChart.natural ((Polynomial.C.comp MvPolynomial.C).comp ι)
      ((Polynomial.C.comp MvPolynomial.C) t) (Polynomial.X+(Polynomial.C.comp MvPolynomial.C) (ι x))
      (b.map MvPolynomial.C+Polynomial.X^k*C (MvPolynomial.X (0:Fin 2)))
      (b.derivative.map MvPolynomial.C+(k:(MixedCubicChart.Aux R)[X])*Polynomial.X^(k-1)*C (MvPolynomial.X (0:Fin 2))+
        Polynomial.X^k*C (MvPolynomial.X (1:Fin 2))) f
    change f.comp (MixedCubicChart.chart ι t x b k)=_ at source
    simp only [ct,RingHom.comp_apply,fc,map_add,map_mul,map_pow,map_natCast,px,pu,pv,pb] at source
    unfold MixedCubicChart.read at source
    rw [label,physical] at source
    change f.comp (MixedCubicChart.chart ι t x b k)=eval₂RingHom (eval₂RingHom (C.comp ψ) (C b+C h^k*Polynomial.X)) (C b.derivative+(k:F)*C h^(k-1)*Polynomial.X+C h^k*v) at source
    simp only [←C_pow] at source
    have ev:=RingHom.congr_fun source (law A B)
    change f (MixedCubicChart.chart ι t x b k (law A B))=(eval₂RingHom readY (speed+C (h^k)*v)) (law A B) at ev
    have dv:=map_dvd f cut
    rw [ev,map_pow,px,←C_pow,law,map_sub,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,eval₂_C] at dv
    exact dv
  exact proj

/-- Extract the coefficient of U²W at a pole of arbitrary multiplicity.
Subtracting two evaluations in W retains precisely the slope coefficient. -/
theorem symbol {R:Type} [CommRing R] (ι:L→+*R) (t:R) (x:L) (b:R[X]) (A B:Ordinate)
    (quad:A.natDegree≤2) (k n:ℕ) (cut:Polynomial.X^n∣MixedCubicChart.chart ι t x b k (law A B)):
    Polynomial.X^n∣Polynomial.X^(3*k)*taylor (ι x) ((A.coeff 2).map (eval₂RingHom ι t)):=by
  let F:=Polynomial R[X]
  let h:=(Polynomial.X:R[X])
  let tagMap:L[X]→+*R:=eval₂RingHom ι t
  let ψ:CurvatureSquares.Bi L→+*R[X]:=(taylorAlgHom (ι x)).toRingHom.comp (mapRingHom tagMap)
  let sh:=C (h^k)*(Polynomial.X:F)
  let readY:Ordinate→+*F:=eval₂RingHom (C.comp ψ) (C b+sh)
  let speed:=C b.derivative+(k:F)*C (h^(k-1))*Polynomial.X
  have proj:=projections ι t x b A B k n cut
  have diff:=dvd_sub (proj 1) (proj 0)
  have identical:readY A*(speed+C (h^k)*1)-readY B-(readY A*(speed+C (h^k)*0)-readY B)=C (h^k)*readY A:=by ring
  rw [identical] at diff
  have cf:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp diff 2
  rw [coeff_C_mul] at cf
  have form:readY A=(taylor b (A.map ψ)).comp sh:=by
    rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,comp,eval₂_map,add_comm sh];rfl
  have top:(taylor b (A.map ψ)).coeff 2=ψ (A.coeff 2):=by
    rw [←coeff_map]
    have cap:=(natDegree_map_le (p:=A) (f:=ψ)).trans quad
    rcases lt_or_eq_of_le cap with small|full
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor ..).trans_lt small),coeff_eq_zero_of_natDegree_lt small]
    · rw [←full,coeff_taylor_natDegree,coeff_natDegree]
  rw [form,show sh=C (h^k)*Polynomial.X from rfl,comp_C_mul_X_coeff,top] at cf
  change h^n∣h^(3*k)*ψ (A.coeff 2)
  convert cf using 1 <;> rw [show 3*k=k+k+k by omega,pow_add,pow_add] <;> ring

open MixedCubicPole (Local base incl parameter)

private theorem lose {R:Type*} [CommRing R] (P:R[X]) (k n:ℕ) (cut:Polynomial.X^n∣Polynomial.X^k*P):
    Polynomial.X^(n-k)∣P:=by
  apply X_pow_dvd_iff.mpr;intro i hi
  have low:=X_pow_dvd_iff.mp cut (k+i) (by omega)
  simpa only [coeff_X_pow_mul',Nat.le_add_right,ite_true,Nat.add_sub_cancel_left] using low

private theorem unscale {R:Type*} [CommRing R] (P:Polynomial R[X]) (b:R[X]) (k n j:ℕ)
    (degree:P.natDegree≤j) (large:k*j<n)
    (cut:C ((Polynomial.X:R[X])^n)∣(taylor b P).comp (C ((Polynomial.X:R[X])^k)*Polynomial.X)):
    P.map (evalRingHom 0)=0:=by
  apply (taylor_eq_zero ((evalRingHom (0:R)) b) _).mp;rw [←map_taylor P b (evalRingHom 0)]
  apply Polynomial.ext;intro i;rw [coeff_map,coeff_zero,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  by_cases ok:i≤j
  · have cf:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp cut i
    rw [comp_C_mul_X_coeff,mul_comm,←pow_mul] at cf
    exact X_pow_dvd_iff.mp (lose _ _ _ cf) 0 (by have:=Nat.mul_le_mul_left k ok;omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor ..).le.trans_lt (degree.trans_lt (by omega))),coeff_zero]

private theorem zero_fibres {R:Type} [CommRing R] (ι:L→+*R) (t:R) (x:L) (b:R[X]) (A B:Ordinate)
    (ac:A.natDegree≤2) (bc:B.natDegree≤3) (k:ℕ) (pos:0<k)
    (cut:Polynomial.X^(3*k+2)∣MixedCubicChart.chart ι t x b k (law A B)):
    let ψ:=((taylorAlgHom (ι x)).toRingHom).comp (mapRingHom (eval₂RingHom ι t))
    (A.map ψ).map (evalRingHom 0)=0 ∧ (B.map ψ).map (evalRingHom 0)=0:=by
  let h:=(Polynomial.X:R[X])
  let ψ:=((taylorAlgHom (ι x)).toRingHom).comp (mapRingHom (eval₂RingHom ι t))
  let sh:=C (h^k)*Polynomial.X
  let readY:Ordinate→+*Polynomial R[X]:=eval₂RingHom (C.comp ψ) (C b+sh)
  let speed:=C b.derivative+(k:Polynomial R[X])*C (h^(k-1))*Polynomial.X
  have proj:=projections ι t x b A B k (3*k+2) cut
  dsimp only at proj
  change ∀ v:Polynomial R[X],C (h^(3*k+2))∣readY A*(speed+C (h^k)*v)-readY B at proj
  have diff:=dvd_sub (proj 1) (proj 0)
  rw [show readY A*(speed+C (h^k)*1)-readY B-(readY A*(speed+C (h^k)*0)-readY B)=C (h^k)*readY A by ring] at diff
  have da:C (h^(2*k+2))∣readY A:=by
    apply (Polynomial.C_dvd_iff_dvd_coeff ..).mpr;intro i
    have cf:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp diff i
    rw [coeff_C_mul] at cf
    simpa only [show 3*k+2-k=2*k+2 by omega] using lose _ k (3*k+2) cf
  have form (P:Ordinate):readY P=(taylor b (P.map ψ)).comp sh:=by
    rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,comp,eval₂_map,add_comm sh];rfl
  have za:(A.map ψ).map (evalRingHom 0)=0:=
    unscale _ b k (2*k+2) 2 ((natDegree_map_le ..).trans ac) (by omega) (form A ▸ da)
  let T:=B.map ψ-C b.derivative*A.map ψ
  have source:C (h^(3*k+1))∣readY B-C b.derivative*readY A:=by
    have s:=mul_dvd_mul da (dvd_refl (C (h^(k-1)):Polynomial R[X]))
    rw [←C_mul,←pow_add,show 2*k+2+(k-1)=3*k+1 by omega] at s
    have tail:=dvd_mul_of_dvd_left s ((k:Polynomial R[X])*Polynomial.X)
    have main:=((_root_.map_dvd Polynomial.C (pow_dvd_pow h (Nat.le_succ (3*k+1)))).trans (proj 0))
    have diff:=dvd_sub tail main
    convert diff using 1 <;> dsimp [speed] <;> ring
  have zt:T.map (evalRingHom 0)=0:=by
    have bound:T.natDegree≤3:=
      (natDegree_sub_le ..).trans (max_le ((natDegree_map_le ..).trans bc)
        ((natDegree_C_mul_le ..).trans ((natDegree_map_le ..).trans (ac.trans (by decide)))))
    apply unscale T b k (3*k+1) 3 bound (by omega)
    unfold T;rw [map_sub,taylor_mul,taylor_C,sub_comp,mul_comp,C_comp,←form,←form];exact source
  have zb:(B.map ψ).map (evalRingHom 0)=0:=by
    dsimp only [T] at zt;rw [Polynomial.map_sub,Polynomial.map_mul,za,mul_zero,sub_zero] at zt;exact zt
  exact ⟨za,zb⟩

/-- A primitive cubic chart has native order at most 3k+1. This
implies the 4k price for every positive pole multiplicity. -/
theorem primitive (t x:L) (b:(Local t)[X]) (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B))
    (ac:A.natDegree≤2) (bc:B.natDegree≤3) (k:ℕ) (pos:0<k):
    ¬Polynomial.X^(3*k+2)∣MixedCubicChart.chart (base t) (parameter t) x b k (law A B):=by
  intro cut
  let R:=Local t
  let j:=incl t
  have id:eval₂RingHom (base t) (parameter t)=j:=by
    apply Polynomial.ringHom_ext
    · intro a;exact eval₂_C ..
    · exact eval₂_X ..
  let ψ:=((taylorAlgHom (base t x)).toRingHom).comp (mapRingHom j)
  have vanish:=zero_fibres (base t) (parameter t) x b A B ac bc k pos cut
  dsimp only at vanish;rw [id] at vanish
  obtain ⟨za,zb⟩:=vanish
  change (A.map ψ).map (evalRingHom 0)=0 at za
  change (B.map ψ).map (evalRingHom 0)=0 at zb
  have fibre (P:Ordinate):(P.map ψ).map (evalRingHom 0)=(MixedCubicPrepare.fibre x P).map j:=by
    apply Polynomial.ext;intro i;simp only [MixedCubicPrepare.fibre,coe_mapRingHom,coeff_map,coe_evalRingHom]
    change (taylor (j (C x)) ((P.coeff i).map j)).eval 0=j ((P.coeff i).eval (C x))
    rw [←map_taylor,eval_map,←map_zero j]
    have eq:=Polynomial.hom_eval₂ (taylor (C x) (P.coeff i)) (RingHom.id L[X]) j 0
    simp only [RingHom.comp_id,eval₂_id] at eq
    rw [←eq];simp [Polynomial.taylor_apply,eval_comp]
  have inject:Function.Injective j:=IsLocalization.injective R (MixedCubicPole.prime t).primeCompl_le_nonZeroDivisors
  rw [fibre] at za zb
  rcases MixedCubicPrepare.fibre_live A B an ir x with live|live
  · exact live ((Polynomial.map_eq_zero_iff inject).mp za)
  · exact live ((Polynomial.map_eq_zero_iff inject).mp zb)

#print axioms primitive
private theorem code_coefficients {R:Type} [CommRing R] (ι:L→+*R) (t:R) (A B:Ordinate)
    (ac:A.natDegree≤2) (x w:L) (n:ℕ) (high:3≤n)
    (cut:Polynomial.X^n∣MixedCubicChart.chart ι t x (C (ι w)) 1 (law A B)):
    let ψ:=((taylorAlgHom (ι x)).toRingHom).comp (mapRingHom (eval₂RingHom ι t))
    (A.map ψ).map (evalRingHom 0)=0 ∧ Polynomial.X^(n-1)∣taylor (ι w) ((B.map ψ).map (evalRingHom 0)):=by
  let h:=(Polynomial.X:Polynomial R)
  let b:Polynomial R:=C (ι w)
  let ψ:=((taylorAlgHom (ι x)).toRingHom).comp (mapRingHom (eval₂RingHom ι t))
  let sh:=C h*Polynomial.X
  let readY:Ordinate→+*Polynomial (Polynomial R):=eval₂RingHom (C.comp ψ) (C b+sh)
  let shift (P:Ordinate):=taylor b (P.map ψ)
  have coefficient (P:Ordinate) (i:ℕ):(readY P).coeff i=(shift P).coeff i*h^i:=by
    have eq:readY P=(shift P).comp sh:=by
      dsimp only [shift];rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,comp,eval₂_map,add_comm sh];rfl
    rw [eq,show sh=C h*Polynomial.X from rfl,comp_C_mul_X_coeff]
  have proj:=projections ι t x b A B 1 n cut
  dsimp only at proj
  have power:h^1=h:=pow_one _
  have deriv:b.derivative=0:=derivative_C ..
  simp only [pow_one,Nat.sub_self,pow_zero,map_one,Nat.cast_one,one_mul,deriv,map_zero,zero_add] at proj
  change ∀ v:Polynomial (Polynomial R),C (h^n)∣readY A*(Polynomial.X+C h*v)-readY B at proj
  have main:=proj 0;rw [mul_zero,add_zero] at main
  have diff:=dvd_sub (proj 1) main
  rw [show readY A*(Polynomial.X+C h*1)-readY B-(readY A*Polynomial.X-readY B)=C h*readY A by ring] at diff
  have slope (i:ℕ):h^(n-1)∣h^i*(shift A).coeff i:=by
    have z:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp diff i;rw [coeff_C_mul,coefficient] at z
    apply lose _ 1 n;rw [pow_one,mul_comm (h^i)];exact z
  have ordinate (i:ℕ):h^n∣h^i*(shift A).coeff i-h^(i+1)*(shift B).coeff (i+1):=by
    have z:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp main (i+1)
    simpa only [coeff_sub,coeff_mul_X,coefficient,mul_comm (h^i),mul_comm (h^(i+1))] using z
  have eval_shift (P:Ordinate):(shift P).map (evalRingHom 0)=taylor (ι w) ((P.map ψ).map (evalRingHom 0)):=by
    dsimp only [shift];rw [map_taylor,show (evalRingHom 0) b=ι w from eval_C ..]
  constructor
  · apply (taylor_eq_zero (ι w) _).mp;rw [←eval_shift];apply Polynomial.ext;intro i
    rw [coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,coeff_zero]
    by_cases small:i≤2
    · have li:i+1≤n:=by omega
      have dv:=(pow_dvd_pow h li).trans (ordinate i)
      have dv':h^(i+1)∣h^i*(shift A).coeff i:=by
        simpa only [sub_add_cancel] using dvd_add dv (dvd_mul_right (h^(i+1)) ((shift B).coeff (i+1)))
      exact X_pow_dvd_iff.mp (lose _ i (i+1) dv') 0 (by omega)
    · have deg:(shift A).natDegree≤2:=(natDegree_taylor ..).le.trans ((natDegree_map_le ..).trans ac)
      rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt (by omega)),coeff_zero]
  · rw [←eval_shift];apply X_pow_dvd_iff.mpr;intro i hi
    rw [coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
    cases i with
    | zero=>
      have z:=(Polynomial.C_dvd_iff_dvd_coeff ..).mp main 0
      simp only [coeff_sub,coeff_mul_X_zero,coefficient,pow_zero,mul_one,zero_sub,dvd_neg] at z
      exact X_pow_dvd_iff.mp z 0 (by omega)
    | succ i=>
      have g:=(pow_dvd_pow h (show i+2≤n-1 by omega)).trans (slope i)
      have v:=(pow_dvd_pow h (show i+2≤n by omega)).trans (ordinate i)
      have v':h^(i+2)∣h^(i+1)*(shift B).coeff (i+1):=by simpa only [sub_sub_cancel] using dvd_sub g v
      exact X_pow_dvd_iff.mp (lose _ (i+1) (i+2) v') 0 (by omega)

/-- Third-order received contact kills the entire slope fibre and forces
a double ordinate root. Fourth order forces a triple ordinate root. -/
theorem code_shape (A B:Ordinate) (ac:A.natDegree≤2) (x w:L) (n:ℕ) (high:3≤n)
    (cut:Polynomial.X^n∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 (law A B)):
    MixedCubicPrepare.fibre x A=0 ∧
      Polynomial.X^(n-1)∣taylor (C w) (MixedCubicPrepare.fibre x B):=by
  have result:=code_coefficients (Polynomial.C:L→+*L[X]) Polynomial.X A B ac x w n high cut
  let ψ:=((taylorAlgHom (C x)).toRingHom).comp (mapRingHom (eval₂RingHom (Polynomial.C:L→+*L[X]) Polynomial.X))
  have eq (P:Ordinate):(P.map ψ).map (evalRingHom 0)=MixedCubicPrepare.fibre x P:=by
    apply Polynomial.ext;intro i;rw [MixedCubicPrepare.fibre,coe_mapRingHom,coeff_map,coeff_map,coeff_map]
    have id:eval₂RingHom (Polynomial.C:L→+*L[X]) Polynomial.X=RingHom.id L[X]:=by
      apply RingHom.ext;intro f;exact eval₂_C_X
    change (taylor (C x) ((P.coeff i).map _)).eval 0=(P.coeff i).eval (C x)
    rw [id,Polynomial.map_id];simp [taylor_apply,eval_comp]
  change (A.map ψ).map (evalRingHom 0)=0 ∧ _∣taylor _ ((B.map ψ).map (evalRingHom 0)) at result
  simpa only [eq] using result

#print axioms code_shape

/-- A third-order chart over a specialized tag gives a double root in
the corresponding physical fibre. The received value can vary with the tag. -/
theorem specialized_double_root (A B : Ordinate) (ac : A.natDegree ≤ 2) (t x y : L)
    (cut : Polynomial.X ^ 3 ∣ MixedCubicChart.chart (RingHom.id L) t x (C y) 1 (law A B)) :
    Polynomial.X ^ 2 ∣ taylor y ((MixedCubicPrepare.fibre x B).map (evalRingHom t)) := by
  have h := (code_coefficients (RingHom.id L) t A B ac x y 3 le_rfl cut).2
  let ψ := (taylorAlgHom x).toRingHom.comp (mapRingHom (evalRingHom t))
  have eq : (B.map ψ).map (evalRingHom 0) = (MixedCubicPrepare.fibre x B).map (evalRingHom t) := by
    apply Polynomial.ext
    intro i
    simp only [MixedCubicPrepare.fibre, coe_mapRingHom, coeff_map, coe_evalRingHom]
    change (taylor x ((B.coeff i).map (evalRingHom t))).eval 0 = ((B.coeff i).eval (C x)).eval t
    rw [← coeff_zero_eq_eval_zero, taylor_coeff_zero, CurvatureSquares.node_eval]
  exact eq ▸ (show Polynomial.X ^ 2 ∣ taylor y ((B.map ψ).map (evalRingHom 0)) from h)

/-- Excess native order is supported on the same physical polynomial at
every tag. Injectivity of the local coefficient map descends the Taylor
zeros before selecting any single specialization. -/
theorem excess (t x:L) (b:(Local t)[X]) (A B:Ordinate) (quad:A.natDegree≤2) (k n:ℕ)
    (cut:Polynomial.X^n∣MixedCubicChart.chart (base t) (parameter t) x b k (law A B)):
    Polynomial.X^(n-3*k)∣taylor (C x) (A.coeff 2):=by
  have id:eval₂RingHom (base t) (parameter t)=incl t:=by
    apply Polynomial.ringHom_ext
    · intro a;exact eval₂_C ..
    · exact eval₂_X ..
  have c:=symbol (base t) (parameter t) x b A B quad k n cut
  rw [id,show base t x=incl t (C x) from rfl,←map_taylor] at c
  have inject:Function.Injective (incl t):=IsLocalization.injective (Local t) (MixedCubicPole.prime t).primeCompl_le_nonZeroDivisors
  apply X_pow_dvd_iff.mpr;intro j hj
  have z:=X_pow_dvd_iff.mp c (3*k+j) (by omega)
  rw [coeff_X_pow_mul',if_pos (Nat.le_add_right ..),Nat.add_sub_cancel_left,coeff_map] at z
  exact inject (z.trans (map_zero _).symm)

/-- Sum the excess over a complete pole block and pay for the disjoint
deep zeros from the same degree. The chosen tag may vary at every pole. -/
theorem total (A B:Ordinate) (quad:A.natDegree=2) (I D:Finset L) (disjoint:Disjoint I D) (k n:L→ℕ)
    (cuts:∀ x∈I,∃ (t:L) (b:(Local t)[X]),Polynomial.X^(n x)∣MixedCubicChart.chart (base t) (parameter t) x b (k x) (law A B))
    (deep:∀ x∈D,(A.coeff 2).eval (C x)=0):
    (∑ x∈I,n x)+D.card≤3*(∑ x∈I,k x)+(A.coeff 2).natDegree:=by
  let P:=A.coeff 2
  have live:P≠0:=by dsimp [P];rw [←quad,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (fun z=>by simp [z] at quad)
  obtain ⟨t,top⟩:=MixedCubicReference.live_slice P live
  let Q:=P.map (evalRingHom t)
  let power (x:L):=if x∈I then n x-3*k x else 1
  have each (x:L) (hx:x∈I∪D):(Polynomial.X-C x)^(power x)∣Q:=by
    by_cases hi:x∈I
    · obtain ⟨s,b,cut⟩:=cuts x hi
      let j:=n x-3*k x
      have ex:=excess s x b A B quad.le (k x) (n x) cut
      have eq:=map_dvd (mapRingHom (evalRingHom t)) ex
      change (Polynomial.X^j).map (evalRingHom t)∣(taylor (C x) P).map (evalRingHom t) at eq
      rw [Polynomial.map_pow,map_X,map_taylor,coe_evalRingHom,eval_C] at eq
      have un:=map_dvd (taylorAlgHom (-x)).toRingHom eq
      simpa [power,hi,j,taylorAlgHom_apply,taylor_taylor,taylor_X,sub_eq_add_neg,Q] using un
    · have hd: x∈D:=(mem_union.mp hx).resolve_left hi
      simp only [power,if_neg hi,pow_one];apply dvd_iff_isRoot.mpr
      change (P.map (evalRingHom t)).eval x=0
      have eq:=Polynomial.hom_eval₂ P (RingHom.id L[X]) (evalRingHom t) (C x)
      simp only [eval₂_id,RingHom.comp_id,coe_evalRingHom,eval_C] at eq
      rw [eval_map,←eq,show P.eval (C x)=0 from deep x hd,eval_zero]
  have div:(∏ x∈I∪D,(Polynomial.X-C x)^(power x))∣Q:=prod_dvd_of_isRelPrime
    (fun x _ y _ ne=>((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).pow ..).isRelPrime) each
  have bound:=(natDegree_le_of_dvd div top).trans (natDegree_map_le ..)
  rw [natDegree_prod _ _ (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))] at bound
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_union disjoint] at bound
  have onI:(∑ x∈I,power x)=∑ x∈I,(n x-3*k x):=sum_congr rfl (fun x h=>if_pos h)
  have onD:(∑ x∈D,power x)=D.card:=by
    calc
      _=∑ _x∈D,1:=sum_congr rfl (fun x hd=>if_neg (fun hi=>Finset.disjoint_left.mp disjoint hi hd))
      _=_:=by simp
  rw [onI,onD] at bound
  have upper:(∑ x∈I,n x)≤3*(∑ x∈I,k x)+∑ x∈I,(n x-3*k x):=by
    rw [mul_sum,←sum_add_distrib];exact sum_le_sum (fun x _=>by omega)
  dsimp [P] at bound;omega

/-- The two native-order credits on each retained word. The single
reference exception is chosen before the hit and pole sets. -/
theorem word_credit {α:Type*} (T:Finset α) (S:α → Polynomial L) (inj:Set.InjOn S (T:Set α))
    (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B)) (quad:A.natDegree=2) (bc:B.natDegree≤3)
    (d:ℕ) (dp:0<d) (cap:∀ z∈T,(S z).natDegree≤d):
    ∃ exc:Finset α,exc⊆T ∧ exc.card≤1 ∧ ∀ z∈T,z∉exc →
      ∀ (hits poles deep:Finset L) (codeCost poleCost multiplicity:L→ℕ),
      Disjoint poles deep →
      (∀ x∈deep,∃ w:L,Polynomial.X^3∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C w)) 1 (law A B)) →
      (∀ x∈hits,codeCost x≤3 ∧ (3≤codeCost x→x∈deep) ∧ (2≤codeCost x →
        Polynomial.X^2∣MixedCubicChart.chart C (Polynomial.X:L[X]) x (C (C ((S z).eval x))) 1 (law A B))) →
      (∀ x∈poles,0<multiplicity x ∧ ∃ (t:L) (b:(Local t)[X]),Polynomial.X^(poleCost x)∣
        MixedCubicChart.chart (base t) (parameter t) x b (multiplicity x) (law A B)) →
      let W:=MixedCubicWeight.height d (law A B)
      let cost:=(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x)
      let H:=∑ x∈poles,multiplicity x
      3*d-1+(deep\hits).card+cost≤W+2*hits.card+3*H ∧
        2*d-1+(deep\hits).card+cost≤W+hits.card+4*H+(hits∩deep).card:=by
  obtain ⟨exc,sub,one,ref⟩:=MixedCubicReference.credit T S inj A B d dp quad cap
  refine ⟨exc,sub,one,?_⟩
  intro z hz regular hits poles deep codeCost poleCost mult apart deepOrders codes locals
  have fibres (x:L) (hx:x∈deep):A.map (evalRingHom (C x))=0:=by
    obtain ⟨w,order⟩:=deepOrders x hx
    exact (code_shape A B quad.le x w 3 le_rfl order).1
  let hi:=hits.filter (fun x=>2≤codeCost x)
  have fitD:(hits∩deep).card+(deep\hits).card=deep.card:=by
    rw [inter_comm];exact card_inter_add_card_sdiff ..
  have refbound:=ref z hz regular hi (deep\hits)
    (disjoint_left.mpr (fun _ hi hd=>(mem_sdiff.mp hd).2 (mem_filter.mp hi).1))
    (fun x h=>(codes x (mem_filter.mp h).1).2.2 (mem_filter.mp h).2)
    (fun x h=>fibres x (mem_sdiff.mp h).1)
  have top:=MixedCubicReference.top_weight A B d dp quad
  have pole:=total A B quad poles deep apart mult poleCost (fun x hx=>(locals x hx).2) (fun x hx=>by
    have eq:=congrArg (fun E:Polynomial L[X]=>E.coeff 2) (fibres x hx)
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using eq)
  have uniform:(∑ x∈poles,poleCost x)≤4*(∑ x∈poles,mult x):=by
    rw [mul_sum];apply sum_le_sum;intro x hx
    obtain ⟨positive,t,b,cut⟩:=locals x hx
    by_contra! big
    exact primitive t x b A B an ir quad.le bc (mult x) positive ((pow_dvd_pow _ (by omega)).trans cut)
  have first:(∑ x∈hits,codeCost x)≤2*hits.card+(hits∩deep).card:=by
    calc
      (∑ x∈hits,codeCost x)≤∑ x∈hits,(2+if x∈deep then 1 else 0):=by
        apply sum_le_sum;intro x hx;obtain ⟨bound,three,_⟩:=codes x hx
        by_cases mem:x∈deep
        · simp only [mem,ite_true];(try split_ifs) <;> omega
        · have tiny:codeCost x≤2:=by by_contra! big;exact mem (three big)
          simp only [mem,ite_false];(try split_ifs) <;> omega
      _=_:=by simp [sum_add_distrib,Finset.sum_ite_mem,Nat.mul_comm]
  have second:(∑ x∈hits,codeCost x)≤hits.card+hi.card+(hits∩deep).card:=by
    calc
      (∑ x∈hits,codeCost x)≤∑ x∈hits,(1+(if 2≤codeCost x then 1 else 0)+(if x∈deep then 1 else 0)):=by
        apply sum_le_sum;intro x hx;obtain ⟨bound,three,_⟩:=codes x hx
        by_cases mem:x∈deep
        · simp only [mem,ite_true];(try split_ifs) <;> omega
        · have tiny:codeCost x≤2:=by by_contra! big;exact mem (three big)
          simp only [mem,ite_false];(try split_ifs) <;> omega
      _=_:=by simp [hi,sum_add_distrib,Finset.sum_ite_mem,←sum_filter]
  dsimp only;omega

#print axioms word_credit
#print axioms total
#print axioms symbol
end
end Research6977.MixedCubicPoleCredit

end Port_MixedCubicPoleCredit
