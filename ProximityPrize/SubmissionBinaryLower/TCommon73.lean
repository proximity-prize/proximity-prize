import ProximityPrize.SubmissionBinaryLower.LogRate72
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DegF78

variable {a b g t m Ydeg78 w h r f q v s z u : ℕ}

theorem range (j : a+g=65536+t) (d : b+g=Ydeg78)
    (lo : 65351≤Ydeg78+t) (hi : Ydeg78+t≤66679)
    (top : Ydeg78=max (32*t+16) (32*m)) (wd : 32*w≤32*t+Ydeg78)
    (ch : 30*a≤31*w) (ch' : 30*a≤31*h) (hd : h+g=33*t+a) :
    1910≤t ∧ t≤2030 ∧ 63000≤Ydeg78 ∧ Ydeg78≤64800 ∧
    2750≤a ∧ a≤4200 ∧ b≤1370 ∧ 2640≤w := by
  omega

theorem roots (j : a+g=65536+t) (d : b+g=Ydeg78)
    (lo : 65351≤Ydeg78+t) (hi : Ydeg78+t≤66679)
    (top : Ydeg78=max (32*t+16) (32*m)) (wd : 32*w≤32*t+Ydeg78)
    (ch : 30*a≤31*w) (ch' : 30*a≤31*h) (hd : h+g=33*t+a)
    (zz : 31*z≤a) (vv : 32*v=a+z) (ss : s+z=v) (tt : 32*q+a=h+z)
    (ff : 32*f≤t+b+z) (rr : 32*r+16≤b+z+max (t+16) m)
    (uu : 32*u≤b+z+max (t+16) m) :
    z≤136 ∧ 85≤v ∧ v≤136 ∧ s≤132 ∧ f≤108 ∧ q≤108 ∧ r≤110 ∧ u≤110 := by
  omega

theorem zeroStart (j : a+Ydeg78=65536+t)
    (lo : 65351≤Ydeg78+t) (hi : Ydeg78+t≤66679)
    (top : Ydeg78=max (32*t+16) (32*m))
    (wd : 32*w≤32*t+Ydeg78) (eq : w=33*t+a)
    (ta : t%32=0) (aa : a%32=0) :
    (t=0 ∨ t=32 ∨ t=64) ∧ t<m ∧ m≠16+32*t+a := by
  omega

theorem zeroEnd (j : a+Ydeg78=65536+t)
    (lo : 65351≤Ydeg78+t) (hi : Ydeg78+t≤66679)
    (top : Ydeg78=max (32*t+16) (32*m))
    (wd : 32*w≤32*t+Ydeg78) (eq : w=33*t+a)
    (ta : t%32=0) (aa : a%32=0) (md : max m (16+32*t+a)%32=0) :
    m=2048 ∧ a=t ∧ (t=0 ∨ t=32) := by
  omega

theorem flat (s1 : s≤129) (height : s+32*f=2048)
    (shape : f%32=0 ∨ f%32=16) : f=64 ∧ s=0 := by
  omega

end ProximityPrize.SubmissionBinaryLower.DegF78
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.Coeff78
open BinaryField BF64
private abbrev e (n:ℕ):BF64 := BF64.ofBitVec (BitVec.ofNat 64 n)
private def det (a b c d f g x y z:BF64) : BF64 :=
 a*(f*z+g*y)+b*(d*z+g*x)+c*(d*y+f*x)
private def a0 : BF64 := e 9790303672268925674
private def a1 : BF64 := e 12512217216284816199
private def a2 : BF64 := e 15564115458513917550
private def b0 : BF64 := e 6968005807143142718
private def b1 : BF64 := e 6599959795977431681
private def b2 : BF64 := e 6318006798845402184
private def c0 : BF64 := e 12650599774402462991
private def c1 : BF64 := e 6999958194050891920
private def c2 : BF64 := e 11585076597524068211
private def d0 : BF64 := e 2322049297448366215
private def d1 : BF64 := e 7356811269969866638
private def d2 : BF64 := e 495541006127658561
theorem delta2 : a1*b2+b1*a2 = e 8594864891177022293 := by decide +kernel
theorem delta3 : det a0 b0 c0 a1 b1 c1 a2 b2 c2 = e 7809581810461514349 := by decide +kernel
theorem left3 : det d0 b0 c0 d1 b1 c1 d2 b2 c2 = e 14575842679936056251 := by decide +kernel
theorem right3 : det a0 d0 c0 a1 d1 c1 a2 d2 c2 = e 17900466663577017690 := by decide +kernel
theorem roots :
  c0^32 = e 17888673349677367955 ∧ d0^32 = e 10515810289841643478 ∧ (e 17888673349677367955)^32 = e 4988504664836800160 ∧
  c1^32 = e 7210186885956321138 ∧ d1^32 = e 10001370111586582592 ∧ (e 7210186885956321138)^32 = e 3972869077522383867 ∧
  c2^32 = e 6279147176467313812 ∧ d2^32 = e 1593829422508294271 ∧ (e 6279147176467313812)^32 = e 17193511660694567723 := by decide +kernel
theorem flags : e 8594864891177022293 ≠ 0 ∧ e 7809581810461514349 ≠ 0 ∧ e 17900466663577017690 * (e 7809581810461514349)^32 ≠ e 14575842679936056251 * (e 14575842679936056251)^32 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.Coeff78
end
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace uAny
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients of the expansion at a variable base point. -/
def jet (p:F[X]) : F[X][X] := taylor Polynomial.X (p.map C)

theorem jet_coeff (p:F[X]) (i:ℕ) :
    (jet p).coeff i = hasseDeriv i p := by
 rw[jet,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]

theorem jet_zero (p:F[X]) : (jet p).coeff 0 = p := by
 rw[jet_coeff,hasseDeriv_zero];rfl

def line (l a:F[X]) : F[X][X] := l.map C * jet a

theorem line_eval {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X]) (i:ℕ) :
    (((line l a).coeff i).map ι).eval x =
      ((l.map ι) * taylor x (a.map ι)).coeff i := by
 let f : F[X] →+* K := eval₂RingHom ι x
 have cf:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[←coeff_map,line,jet,Polynomial.map_mul,map_taylor,Polynomial.map_map,
     Polynomial.map_map,cf,show f Polynomial.X=x by simp[f]]

private theorem line_ne {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X])
    (az:a≠0) (l0:l.coeff 0=0) (l1:l.coeff 1≠0) :
    ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x ≠ 0 := by
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro h;rw[h,coeff_zero] at c1;contradiction
 have d:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (a.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) az ((taylor_eq_zero _ _).mp e)
 rw[line_eval,rootMultiplicity_eq_natTrailingDegree,←taylor_apply,←d,←natTrailingDegree_mul ln tn]
 exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero ln tn)

theorem order_pow {K:Type} [Field K] (x:K) (p:K[X]) (hn:p≠0) (n:ℕ) :
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i hn) hn),ih,Nat.succ_mul]

theorem uBk8 {K:Type} [Field K] (x:K) (p:K[X]) (dn:p.derivative≠0) :
    rootMultiplicity x p ≤ rootMultiplicity x p.derivative + 1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have dv:(Polynomial.X-C x)^(n+1)∣p := h ▸ pow_rootMultiplicity_dvd p x
  obtain ⟨q,e⟩:=dv
  suffices n≤rootMultiplicity x p.derivative by omega
  apply (le_rootMultiplicity_iff dn).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- If the first six local coefficients are paid by W, only roots of
multiplicity at least six can cost an extra unit. -/
theorem charge (l a u:F[X]) (az:a≠0) (wn:u.derivative≠0) (dv:a∣u)
    (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
    (sm:∀ i:ℕ, i≤31 → a∣u.derivative*(line l a).coeff i) :
    30*a.natDegree ≤ 31*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F →+* K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have an:A≠0:=Polynomial.map_ne_zero az
 have nw:W≠0:=Polynomial.map_ne_zero wn
 have un:u≠0:=by intro h;rw[h,map_zero] at wn;contradiction
 have cmp (x:K) : 30*rootMultiplicity x A ≤ 31*rootMultiplicity x W:=by
  by_cases smal:rootMultiplicity x A≤30
  ·let i:=1+rootMultiplicity x A
   let b:=((line l a).coeff i).map ι
   have be:b.eval x≠0:=line_ne ι x l a az l0 l1
   have bn:b≠0:=by intro z;rw[z,eval_zero] at be;contradiction
   have dd:A ∣ W*b:=by
    have h:=Polynomial.map_dvd ι (sm i (by unfold i;omega))
    rw[Polynomial.map_mul] at h;exact h
   have le:=rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero nw bn) dd x
   rw[rootMultiplicity_mul (mul_ne_zero nw bn),rootMultiplicity_eq_zero (show ¬b.IsRoot x from be)] at le
   omega
  have le:rootMultiplicity x A ≤ rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero un) (Polynomial.map_dvd ι dv) x
  have bound:=uBk8 x (u.map ι) (by rw[derivative_map];exact nw)
  rw[derivative_map] at bound
  change _ ≤ rootMultiplicity x W+1 at bound
  omega
 have div:A^30∣W^31:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 30 an) (pow_ne_zero 31 nw),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A an,order_pow x W nw]
  exact cmp x
 have le:=natDegree_le_of_dvd div (pow_ne_zero 31 nw)
 unfold A W at le
 rwa[natDegree_pow,natDegree_pow,natDegree_map,natDegree_map] at le

theorem jet_mul (p q:F[X]) : jet (p*q)=jet p*jet q:=by
 rw[jet,Polynomial.map_mul,taylor_mul];rfl

theorem jet_add (p q:F[X]) : jet (p+q)=jet p+jet q:=by
 rw[jet,Polynomial.map_add,map_add];rfl

theorem jet_pow (p:F[X]) (n:ℕ) : jet (p^n)=(jet p)^n:=by
 rw[jet,Polynomial.map_pow,taylor_pow];rfl

theorem jet_lin {h:F[X]} (add:AddPoly h) : jet h=h.map C+C h:=by
 let φ:F →+* F[X][X] := C.comp C
 have hh:=add _ φ Polynomial.X (C Polynomial.X)
 have hx:h.eval₂ φ Polynomial.X = h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_C_X]
 have hy:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[hx,hy,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at hh
 exact hh

theorem coeff1 {R:Type} [CommRing R] (u v:R[X]) :
    (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp [Finset.sum_range_succ]

theorem lin_zero {h:F[X]} (add:AddPoly h) : h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (jet_lin add)
 simp only[jet_zero,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)

def beam (J e B:F[X]) : F[X][X] := (C e*jet J-C J*jet e)*jet B

theorem beam_one (J e B:F[X]) :
    (beam J e B).coeff 1=(J*e).derivative*B:=by
 rw[beam,coeff1,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   jet_zero,jet_zero,jet_zero,jet_coeff J,jet_coeff e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])

theorem line_one (l A:F[X]) (l0:l.coeff 0=0) :
    (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,coeff1,coeff_map,coeff_map,l0,map_zero,zero_mul,zero_add,jet_zero]

def Small (p:F[X][X]) (n:ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ n

theorem Small.jetS (p:F[X]) : Small (jet p) p.natDegree:=by
 intro i
 rw[jet_coeff]
 exact (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)

theorem Small.row (p:F[X]) : Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]

theorem Small.fixed (p:F[X]) : Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split <;> simp

theorem Small.mul {p q:F[X][X]} {a b:ℕ} (h:Small p a) (k:Small q b) : Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))

theorem Small.plus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c) : Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem Small.minus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c) : Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem uApm (J e B h p:F[X]) (eq:J=h*e+p) (add:AddPoly h) :
    Small (beam J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have quot:C e*jet J-C J*jet e =
    (C e*h.map C*jet e + C e*jet p) - C p*jet e:=by
  rw[eq,jet_add,jet_mul,jet_lin add,map_add,map_mul];ring
 rw[beam,quot]
 apply Small.mul _ (Small.jetS B)
 apply Small.minus _ ((Small.fixed p).mul (Small.jetS e)) le_rfl (by omega)
 exact (((Small.fixed e).mul (Small.row h)).mul (Small.jetS e)).plus
  ((Small.fixed e).mul (Small.jetS p)) (by omega) (by omega)

theorem uCS1 (l A:F[X]) : Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.jetS A)

theorem jet_freeze (p:F[X]) :
    ∃ q:F[X][X], jet (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have dv:Polynomial.X ∣ jet p - C p:=by rw[X_dvd_iff,coeff_sub,jet_zero,coeff_C_zero,sub_self]
 obtain ⟨q,eq⟩:=dv
 refine ⟨q^32,?_⟩
 rw[jet_pow,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
    add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]

theorem jet_fiber (e p U l:F[X]) (uu:U=l*e^32+p^32) (add:AddPoly l) :
    ∃ q:F[X][X], jet U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain ⟨a,ha⟩:=jet_freeze e
 obtain ⟨b,hb⟩:=jet_freeze p
 refine ⟨jet l*a+b,?_⟩
 rw[uu,jet_add,jet_mul,ha,hb,jet_lin add,map_add,map_mul];ring

theorem residue (e J U l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (i:ℕ) (hi:i<32) :
    G∣(beam J e B).coeff i - e^33*(line l A).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C e*C B*jet A - C A*jet e*jet B
 have mod:beam J e B-C (e^33)*line l A =
     C G*t + Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) mod
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] at h
 exact ⟨_,h⟩

theorem uDbI (G v w:F[X]) (gn:G≠0) (dv:G∣v-w)
    (le:v.natDegree<G.natDegree) (lt:w.natDegree<G.natDegree) : v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have ge:=natDegree_le_of_dvd dv h
 exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt le lt))) ge

private theorem cross76 (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    ∀ i:ℕ, i<32 →
    (beam J e B).coeff i*(line l A).coeff 1=(beam J e B).coeff 1*(line l A).coeff i:=by
 intro i hi
 let R:=beam J e B
 let L:=line l A
 have res (k:ℕ) (hk:k<32) : G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj gg uu add k hk
 have dv:G∣R.coeff i*L.coeff 1 - R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (res i (by omega)) (L.coeff 1))
    (dvd_mul_of_dvd_left (res 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have top (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (uApm J e B h p eq high k) (uCS1 l A m)).trans_lt cost)
 exact uDbI _ _ _ gn dv (top i 1) (top 1 i)
theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    30*A.natDegree ≤ 31*(J*e).derivative.natDegree:=by
 have l0:=lin_zero add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
 intro i hi
 have ex:=cross76 J e U h l p G A B jj gg uu add eq high gn an ab wn l1 cost i (by omega)
 rw[line_one l A l0,beam_one] at ex
 apply ab.dvd_of_dvd_mul_left
 rw[←mul_assoc,mul_comm B,←ex]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem uDdY (J U:F[X]) (jn:J≠0) :
    ∃ G A B m n:F[X],G≠0 ∧ J=G*A ∧ U=G*B ∧ IsCoprime A B ∧ G=J*m+U*n:=by
 let G:=EuclideanDomain.gcd J U
 obtain ⟨A,ha⟩:=EuclideanDomain.gcd_dvd_left J U
 obtain ⟨B,hb⟩:=EuclideanDomain.gcd_dvd_right J U
 change J=G*A at ha
 change U=G*B at hb
 have gn:G≠0:=by intro z;rw[ha,z,zero_mul] at jn;contradiction
 let m:=EuclideanDomain.gcdA J U
 let n:=EuclideanDomain.gcdB J U
 have eq:G=J*m+U*n:=EuclideanDomain.gcd_eq_gcd_ab _ _
 refine ⟨G,A,B,m,n,gn,ha,hb,⟨m,n,?_⟩,eq⟩
 apply mul_left_cancel₀ gn
 rw[ha,hb] at eq
 linear_combination -eq

set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
/-- The first 31 nonconstant Taylor coefficients vanish. -/
private def Still75 (p : F[X]) : Prop :=
 ∀ i : ℕ, 0 < i → i < 32 → (jet p).coeff i = 0
private theorem bin75 (F : Type) [Field F] [CharP F 2] (d : ℕ) :
    (d.choose (d%32) : F) = 1 := by
 let x0 : F[X] := Polynomial.X
 have ht : (x0+1)^32 = x0^32+1 := by
  rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,one_pow]
 have dv : x0^32 ∣ (x0+1)^(32*(d/32))-1 := by
  rw[pow_mul,ht]
  have sq := sub_dvd_pow_sub_pow (x0^32+1) 1 (d/32)
  simpa using sq
 obtain ⟨r,hr⟩:=dv
 have eq : (x0+1)^d = (x0+1)^(d%32)+x0^32*(r*(x0+1)^(d%32)) := by
  calc
   _=(x0+1)^(32*(d/32)+d%32) := by rw[Nat.div_add_mod _ _]
   _=(x0+1)^(32*(d/32))*(x0+1)^(d%32) := pow_add _ _ _
   _=_ := by rw[sub_eq_iff_eq_add.mp hr];ring
 have ex:=congrArg (fun p : F[X] => p.coeff (d%32)) eq
 dsimp only[x0] at ex
 rw[coeff_X_add_one_pow,coeff_add,coeff_X_add_one_pow,Nat.choose_self,Nat.cast_one,
    coeff_X_pow_mul',if_neg (by omega),add_zero] at ex
 exact ex
private theorem Still75.mod32 {p:F[X]} (h:Still75 p) : p.natDegree%32=0 := by
 by_contra ne
 have hz:=h (p.natDegree%32) (by omega) (by omega)
 rw[jet_coeff] at hz
 have eq:=congrArg (fun q:F[X]=>q.coeff (p.natDegree-p.natDegree%32)) hz
 rw[hasseDeriv_coeff,show p.natDegree-p.natDegree%32+p.natDegree%32=p.natDegree by omega,
    bin75,one_mul,coeff_zero] at eq
 have hpn:p≠0:=by intro z;rw[z,natDegree_zero] at ne;contradiction
 exact leadingCoeff_ne_zero.mpr hpn eq
private theorem Still75.mul {p q:F[X]} (hp:Still75 p) (hq:Still75 q):Still75 (p*q):=by
 intro i hi lt
 rw[jet_mul,coeff_mul]
 apply Finset.sum_eq_zero
 rintro ⟨j,k⟩ hjk
 have eq : j+k=i := Finset.mem_antidiagonal.mp hjk
 change (jet p).coeff j*(jet q).coeff k=0
 rcases eq_zero_or_pos j with h|h
 ·rw[hq k (by omega) (by omega),mul_zero]
 rw[hp j h (by omega),zero_mul]
private theorem Still75.add {p q:F[X]} (hp:Still75 p) (hq:Still75 q):Still75 (p+q):=by
 intro i hi lt
 rw[jet_add,coeff_add,hp i hi lt,hq i hi lt,add_zero]
private theorem stillpow75 (p:F[X]): Still75 (p^32):=by
 intro i hi lt
 obtain ⟨q,hq⟩:=jet_freeze p
 rw[hq,coeff_add,coeff_X_pow_mul',if_neg (by omega),coeff_C,if_neg (by omega),add_zero]
private theorem still75_of_rel {A T : F[X]} (cop : IsCoprime A T)
    (rel : ∀ i:ℕ, 0 < i → i<32 → T*(jet A).coeff i=A*(jet T).coeff i) :
    Still75 A := by
 intro i lo hi
 by_cases h:A.natDegree < i
 ·rw[jet_coeff,hasseDeriv_eq_zero_of_lt_natDegree A i h]
 have d:A∣(jet A).coeff i:=cop.dvd_of_dvd_mul_left (by rw[rel i lo hi]; exact dvd_mul_right _ _)
 by_contra n
 have g:=natDegree_le_of_dvd d n
 rw[jet_coeff] at g
 have u:=natDegree_hasseDeriv_le A i
 omega
section
set_option maxHeartbeats 2500000
variable {S N P E U l T F₀:F[X]}

theorem residue78 (shape:U=l*T^32+F₀^32) (add:AddPoly l)
    (eq:E=N^32*P+S*U) (i:ℕ) (hi:i<32) :
    (beam E S 1).coeff i =
    N^32*(beam P S 1).coeff i + S*T^32*(line l S).coeff i := by
  obtain ⟨r,hr⟩:=jet_freeze N
  obtain ⟨v,hv⟩:=jet_fiber T F₀ U l shape add
  have one : jet (1:F[X])=1 := by simp[jet]
  have poly : beam E S 1 =
      C (N^32)*beam P S 1+C (S*T^32)*line l S+
      Polynomial.X^32*(C S*(r*jet P+jet S*v)) := by
    rw[beam,beam,one,line,eq,jet_add,jet_mul,jet_mul,hr,hv,map_add,map_mul,map_mul,map_mul]
    ring
  have h:=congrArg (fun w:F[X][X]=>w.coeff i) poly
  simpa only [coeff_add,coeff_C_mul,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] using h

theorem lift78 (shape:U=l*T^32+F₀^32) (add:AddPoly l)
    (eq:E=N^32*P+S*U) (sm:E.natDegree+2*S.natDegree<32*N.natDegree) :
    ∀ i:ℕ, i<32 →
    (beam P S 1).coeff i*(line l S).coeff 1 =
    (beam P S 1).coeff 1*(line l S).coeff i := by
  intro i hi
  have nn:N≠0:=by intro hz;rw[hz,natDegree_zero] at sm;omega
  have nn32:N^32≠0:=pow_ne_zero _ nn
  have one : jet (1:F[X])=1 := by simp[jet]
  have bd:Small (beam E S 1) (E.natDegree+S.natDegree) := by
    rw[beam,one,mul_one]
    exact ((Small.fixed S).mul (Small.jetS E)).minus
      ((Small.fixed E).mul (Small.jetS S)) (by omega) (le_refl _)
  have lt (k j:ℕ) :
      ((beam E S 1).coeff k*(line l S).coeff j).natDegree<(N^32).natDegree := by
    apply natDegree_mul_le.trans_lt
    apply (Nat.add_le_add (bd k) (uCS1 l S j)).trans_lt
    rw[natDegree_pow]
    omega
  have h1:=residue78 shape add eq 1 (by decide)
  have hi':=residue78 shape add eq i hi
  have dv:N^32 ∣ (beam E S 1).coeff i*(line l S).coeff 1 -
      (beam E S 1).coeff 1*(line l S).coeff i := by
    refine ⟨(beam P S 1).coeff i*(line l S).coeff 1 -
      (beam P S 1).coeff 1*(line l S).coeff i,?_⟩
    rw[hi',h1]
    ring
  have cmp:=uDbI _ _ _ nn32 dv (lt i 1) (lt 1 i)
  rw[hi',h1] at cmp
  apply mul_left_cancel₀ nn32
  linear_combination cmp

theorem liftFlat78 (shape:U=l*T^32+F₀^32) (add:AddPoly l)
    (eq:E=N^32*P+S*U) (l1:l.coeff 1≠0) (sn:S≠0) (tn:T≠0)
    (tz:(P*S).derivative=0) : S.natDegree+32*T.natDegree ≤ E.natDegree := by
  have h:=residue78 shape add eq 1 (by decide)
  rw[beam_one,beam_one,tz,zero_mul,mul_zero,zero_add,mul_one,line_one l S (lin_zero add)] at h
  have lhs:=(natDegree_derivative_le (E*S)).trans (Nat.sub_le _ _)
  rw[h,natDegree_mul (mul_ne_zero sn (pow_ne_zero _ tn)) (mul_ne_zero (C_ne_zero.mpr l1) sn),
    natDegree_mul sn (pow_ne_zero _ tn),natDegree_mul (C_ne_zero.mpr l1) sn,natDegree_pow,natDegree_C] at lhs
  have h2:=lhs.trans natDegree_mul_le
  omega
end
section
set_option maxHeartbeats 2800000
theorem pairLift78 {N P E S e p y M B zeta78 T D R U l:F[X]}
    (add:AddPoly l) (c₀:l*T^32+D^32=e*B*zeta78)
    (c₁:l*R^32+U^32=(p+y*e)*B*zeta78)
    (r:R=e*(zeta78*S)+(M+N^32)*T)
    (u:U=p*(zeta78*S)+(M+N^32)*D)
    (p₀:P=B*(D+y*T)) (e₀:E=B*(U+M*D+y*(R+M*T)))
    (sm:(B*(R+M*T)).natDegree+2*S.natDegree<32*N.natDegree)
    (sm':E.natDegree+2*S.natDegree<32*N.natDegree) :
    (∀ i:ℕ,i<32 → (beam (B*T) S 1).coeff i*(line l S).coeff 1 =
        (beam (B*T) S 1).coeff 1*(line l S).coeff i) ∧
    (∀ i:ℕ,i<32 → (beam P S 1).coeff i*(line l S).coeff 1 =
        (beam P S 1).coeff 1*(line l S).coeff i) := by
  have first:B*(R+M*T)=N^32*(B*T)+S*(l*T^32+D^32) := by
    rw[c₀,r]
    linear_combination (B*M*T)*CharTwo.two_eq_zero (R:=F[X])
  have second:E=N^32*P+S*(l*R^32+U^32) := by
    rw[e₀,p₀,c₁,u,r]
    linear_combination (B*M*(D+y*T))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨lift78 rfl add first sm, lift78 rfl add second sm'⟩
end
section
set_option maxHeartbeats 3700000
variable {l P S:F[X]}

private theorem rootStill78 [PerfectRing F 2] (p:F[X]) (hp:Still75 p) :
    ∃ a:F[X], p=a^32 := by
  let co (n:ℕ) := ((frobeniusEquiv F 2).symm^[5]) (p.coeff n)
  refine ⟨∑ n∈p.support,monomial (n/32) (co n),?_⟩
  have eq:p=∑ n∈p.support,monomial n (p.coeff n) := p.sum_monomial_eq.symm
  rw[show (32:ℕ)=2^5 by decide,sum_pow_char_pow]
  refine eq.trans (Finset.sum_congr rfl ?_)
  intro n hn
  have low:n%32=0 := by
    by_contra h
    have hz:=hp (n%32) (by omega) (by omega)
    rw[jet_coeff] at hz
    have hh:=congrArg (fun f:F[X]=>f.coeff (n-n%32)) hz
    rw[hasseDeriv_coeff,show n-n%32+n%32=n by omega,bin75,one_mul,coeff_zero] at hh
    exact (mem_support_iff.mp hn) hh
  have hc:co n ^ (2^5:ℕ)=p.coeff n:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 5
  rw[monomial_pow,hc,show n/(2^5)*(2^5)=n by norm_num;omega]

private theorem scalarJet78 (add:AddPoly l) (sn:S≠0)
    (tc:∀ i:ℕ,i<32 → (beam P S 1).coeff i*(line l S).coeff 1=
        (beam P S 1).coeff 1*(line l S).coeff i) :
    ∀ i:ℕ,0 < i → i<32 → C (l.coeff 1)*(jet (P*S^31)).coeff i=
        C (l.coeff i)*((P*S).derivative*S^30) := by
  let c:=C (l.coeff 1)
  let W:=(P*S).derivative
  let E:=C (c*S)*beam P S 1-C W*line l S
  have de:Polynomial.X^32 ∣ E := by
    rw[X_pow_dvd_iff]
    intro i hi
    have hp:=tc i hi
    rw[line_one l S (lin_zero add),beam_one,mul_one,mul_comm] at hp
    change (C (c*S)*beam P S 1-C W*line l S).coeff i=0
    rw[coeff_sub,coeff_C_mul,coeff_C_mul]
    exact sub_eq_zero.mpr hp
  have cl:E*jet (S^31)=
      C (S^2*c)*jet (P*S^31)-(C (c*S*P)+C W*l.map C)*jet (S^32) := by
    have one:jet (1:F[X])=1:=by simp[jet]
    dsimp only[E]
    rw[beam,one,mul_one,line,jet_mul]
    simp only[map_mul,map_pow,jet_pow]
    ring
  obtain ⟨p,hp⟩:=jet_freeze S
  have hx:Polynomial.X^32 ∣ C (S^2*c)*jet (P*S^31)-
      (C (c*S*P)+C W*l.map C)*C (S^32) := by
    have h:=dvd_mul_of_dvd_left de (jet (S^31))
    rw[cl,hp] at h
    obtain ⟨r,hr⟩:=h
    refine ⟨r+(C (c*S*P)+C W*l.map C)*p,?_⟩
    linear_combination hr
  intro i lo hi
  have hb:=X_pow_dvd_iff.mp hx i hi
  rw[coeff_sub,coeff_C_mul,coeff_mul_C,coeff_add,coeff_C,if_neg (by omega),zero_add,
     coeff_C_mul,coeff_map] at hb
  apply mul_left_cancel₀ (pow_ne_zero 2 sn)
  change S^2*(c*(jet (P*S^31)).coeff i)=S^2*(C (l.coeff i)*(W*S^30))
  rw[← mul_assoc,sub_eq_zero.mp hb]
  ring
end
section
set_option maxHeartbeats 3200000
variable {l P S:F[X]}

private theorem stillSplit78 [PerfectRing F 2] (add:AddPoly l) (l1:l.coeff 1≠0) (sn:S≠0)
    (tc:∀ i:ℕ,i<32 → (beam P S 1).coeff i*(line l S).coeff 1=
        (beam P S 1).coeff 1*(line l S).coeff i) :
    ∃ a b:F[X],P*S^31=l*b^32+a^32 := by
  let p:=P*S^31
  let r:=C ((l.coeff 1)⁻¹)*((P*S).derivative*S^30)
  have dc:C (l.coeff 1)*r=(P*S).derivative*S^30 := by
    dsimp only[r]
    rw[← mul_assoc,←map_mul,mul_inv_cancel₀ l1,map_one,one_mul]
  have ch (i:ℕ) (lo:0 < i) (hi:i<32) : (jet p).coeff i=C (l.coeff i)*r := by
    apply mul_left_cancel₀ (C_ne_zero.mpr l1)
    rw[mul_left_comm (C (l.coeff 1)) (C (l.coeff i)),dc]
    exact scalarJet78 add sn tc i lo hi
  have dz:Polynomial.X^32 ∣ jet p-(C p+l.map C*C r) := by
    rw[X_pow_dvd_iff]
    intro i hi
    rw[coeff_sub,coeff_add,coeff_mul_C,coeff_map]
    rcases eq_zero_or_pos i with h|h
    ·rw[h,jet_zero,coeff_C_zero,lin_zero add,map_zero,zero_mul,add_zero,sub_self]
    rw[coeff_C,if_neg (by omega),zero_add,ch i h hi,sub_self]
  have d0:derivative (Polynomial.X^32:F[X][X])=0 := by
    rw[show (32:ℕ)=16+16 by decide,pow_add,derivative_mul,mul_comm]
    exact CharTwo.add_self_eq_zero _
  have dl:l.derivative=C (l.coeff 1) := by
    have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (jet_lin add)
    simp only[jet_coeff,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
    exact hh
  obtain ⟨v,hv⟩:=dz
  have dr:=congrArg (fun t:F[X][X]=>t.derivative) hv
  change derivative (jet p-(C p+l.map C*C r))=derivative (Polynomial.X^32*v) at dr
  have dj:(jet p).derivative=jet p.derivative:=by rw[jet,jet,←taylor_derivative,derivative_map]
  have dp:p.derivative=C (l.coeff 1)*r:=by
    have h:=ch 1 (by decide) (by decide)
    rw[jet_coeff,hasseDeriv_one] at h
    exact h
  rw[derivative_sub,dj,dp,jet_mul,derivative_add,derivative_C,zero_add,derivative_mul,
    derivative_C,mul_zero,add_zero,derivative_map,dl,Polynomial.map_C,derivative_mul,
    d0,zero_mul,zero_add] at dr
  have jc (u:F) : jet (C u)=C (C u) := by rw[jet,Polynomial.map_C,taylor_C]
  rw[jc] at dr
  have sr:Still75 r := by
    intro i lo hi
    have h:=congrArg (fun t:F[X][X]=>t.coeff i) dr
    rw[coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C,if_neg (by omega),mul_zero,
       sub_zero,coeff_X_pow_mul',if_neg (by omega)] at h
    exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr l1)
  obtain ⟨b,hb⟩:=rootStill78 r sr
  have su:Still75 (p+l*b^32) := by
    obtain ⟨u,hu⟩:=jet_freeze b
    intro i lo hi
    rw[jet_add,jet_mul l (b^32),jet_lin add,hu,mul_add,coeff_add,coeff_add,ch i lo hi,hb]
    rw[coeff_mul_C,coeff_add,coeff_map,coeff_C,if_neg (by omega),add_zero]
    rw[mul_left_comm _ (Polynomial.X^32),coeff_X_pow_mul',if_neg (by omega),add_zero]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨a,ha⟩:=rootStill78 _ su
  refine ⟨a,b,?_⟩
  change p=_
  rw[←ha,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
end
section
set_option maxHeartbeats 2600000
variable {P Q y l D U T : F[X]}

private theorem leadingJet78 (y P:F[X]) (hp:0<P.natDegree) (i:ℕ) :
    ((y.map C*jet P).coeff i-C (y.coeff i)*P).natDegree < P.natDegree := by
  have he:(y.map C*jet P).coeff i-C (y.coeff i)*P=(y.map C*(jet P-C P)).coeff i:=by
    rw[mul_sub,coeff_sub,coeff_mul_C,coeff_map]
  rw[he,coeff_mul]
  have le:(∑ x∈Finset.antidiagonal i, (y.map C).coeff x.1*(jet P-C P).coeff x.2).natDegree ≤ P.natDegree-1 := by
    apply natDegree_sum_le_of_forall_le
    rintro ⟨j,k⟩ _
    change ((y.map C).coeff j*(jet P-C P).coeff k).natDegree ≤ _
    rw[coeff_map,coeff_sub,coeff_C]
    apply natDegree_mul_le.trans
    rw[natDegree_C,zero_add]
    split
    ·subst k
     rw[jet_zero,sub_self,natDegree_zero]
     omega
    rw[sub_zero,jet_coeff]
    exact (natDegree_hasseDeriv_le _ _).trans (by omega)
  exact le.trans_lt (by omega)

private theorem shortTerm78 (add:AddPoly y) (hp:0<P.natDegree)
    (p0:P=U*T) (un:U≠0) (tn:T≠0) (q0:Q=U*D+y*P)
    (dd:D.natDegree<T.natDegree+8) (i:ℕ) (hi:8 ≤ i) :
    ((jet Q).coeff i-y*(jet P).coeff i-C (y.coeff i)*P).natDegree<P.natDegree := by
  have h:((jet (U*D)).coeff i).natDegree<P.natDegree := by
    rw[jet_coeff,p0,natDegree_mul un tn]
    refine (natDegree_hasseDeriv_le _ _).trans_lt ?_
    have dv:=natDegree_mul_le (p:=U) (q:=D)
    rw[p0,natDegree_mul un tn] at hp
    omega
  rw[q0,jet_add,jet_mul y P,jet_lin add,add_mul,coeff_add,coeff_add,coeff_C_mul,
     ←add_assoc,add_sub_cancel_right,add_sub_assoc]
  exact (natDegree_add_le _ _).trans_lt (max_lt h (leadingJet78 y P hp i))

private theorem short78 (add:AddPoly y) (hp:0<P.natDegree)
    (p0:P=U*T) (un:U≠0) (tn:T≠0) (q0:Q=U*D+y*P)
    (dd:D.natDegree<T.natDegree+8)
    (ne:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8)
    (ep:C (l.coeff 16)*(jet P).coeff 8=C (l.coeff 8)*(jet P).coeff 16)
    (eq:C (l.coeff 16)*(jet Q).coeff 8=C (l.coeff 8)*(jet Q).coeff 16) : False := by
  let R (i:ℕ):=(jet Q).coeff i-y*(jet P).coeff i-C (y.coeff i)*P
  have h (i j:ℕ) (hi:8 ≤ i) : (C (l.coeff j)*R i).natDegree<P.natDegree:=by
    apply natDegree_mul_le.trans_lt
    rw[natDegree_C,zero_add]
    exact shortTerm78 add hp p0 un tn q0 dd i hi
  have hd: C (l.coeff 8)*R 16-C (l.coeff 16)*R 8=
      C (y.coeff 8*l.coeff 16-y.coeff 16*l.coeff 8)*P := by
    dsimp only [R]
    rw[map_sub,map_mul,map_mul]
    linear_combination y*ep - eq
  have low:=(natDegree_sub_le _ _).trans_lt (max_lt (h 16 8 (by decide)) (h 8 16 (by decide)))
  have pn:P≠0:=by intro hz;rw[hz,natDegree_zero] at hp;omega
  rw[hd,natDegree_mul (C_ne_zero.mpr (sub_ne_zero.mpr ne)) pn,natDegree_C] at low
  omega
end
private theorem res76 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (gn:G≠0) (i:ℕ) (hi:i<32)
    : (beam J e B).coeff i-e^33*(line l A).coeff i=G*(beam A (e*B) 1).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C (e*B)*jet A-C A*jet (e*B)
 have ht:beam J e B-C (e^33)*line l A =
     C G*t + Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_mul,jet_mul]
  simp only[map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) ht
 have th:t=beam A (e*B) 1:=by simp[beam,jet,t]
 rw[th] at h
 simpa only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] using h
private theorem residue75 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (gn:G≠0) (i:ℕ) (hi:i<32)
    (ex:(beam J e B).coeff i=e^33*(line l A).coeff i) :
    (e*B)*(jet A).coeff i=A*(jet (e*B)).coeff i := by
 have h:=res76 jj gg uu add gn i hi
 rw[ex,sub_self] at h
 have hz:= (mul_eq_zero.mp h.symm).resolve_left gn
 simp only[beam,show jet (1:F[X])=1 by simp[jet],mul_one,coeff_sub,coeff_C_mul] at hz
 exact sub_eq_zero.mp hz

private theorem dk76 {h:F[X]} (add:AddPoly h) : h.derivative.natDegree=0:=by
 have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (jet_lin add)
 simp only[jet_coeff,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
 rw[hh,natDegree_C]
private theorem sharper76 (J e h p:F[X]) (eq:J=h*e+p) (high:AddPoly h) (lt:e.natDegree<p.natDegree):
 (J*e).derivative.natDegree<e.natDegree+p.natDegree:=by
 have wd:(J*e).derivative=h.derivative*e^2+(p*e).derivative:=by
  rw[eq,add_mul,mul_assoc,←pow_two,derivative_add,derivative_mul,derivative_pow]
  simp[CharTwo.two_eq_zero]
 rw[wd]
 refine natDegree_add_le _ _ |>.trans_lt (max_lt ?_ ?_)
 ·apply natDegree_mul_le.trans_lt
  rw[dk76 high,natDegree_pow];omega
 have dd:=natDegree_mul_le (p:=p) (q:=e)
 by_cases h0:(p*e).natDegree=0
 ·rw[derivative_of_natDegree_zero h0,natDegree_zero];omega
 have de:=natDegree_derivative_lt h0
 omega

private theorem full76 {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
 (l1:l.coeff 1≠0) (jj:S.J=G*A) (gg:S.U=G*B)
 (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0) (wn:(S.J*S.e).derivative≠0)
 (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (hi:S.U.natDegree+S.e.natDegree≤65350)
 (ch:30*A.natDegree ≤31*(S.J*S.e).derivative.natDegree)
 (wd:(S.J*S.e).derivative.natDegree ≤ S.e.natDegree+max S.e.natDegree p.natDegree) :
 ∀ i:ℕ,i<32 → (beam S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=cross76 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=res76 jj gg uu f.low gn
 have l0:=lin_zero f.low
 have tc (i:ℕ) (hi:i<32) :
   (beam A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (beam A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[←mul_assoc,←mul_assoc,←rs i hi,←rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have tz:(A*(S.e*B)).derivative=0:=by
  by_contra nz
  have c:=charge l A (A*(S.e*B)) an nz (dvd_mul_right _ _) l0 l1 (by
   intro i lt
   have t:=tc i (by omega)
   rw[line_one _ _ l0,beam_one,mul_one] at t
   rw[←t,mul_comm _ (C _ * A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=rs 1 (by decide)
  rw[beam_one,beam_one,mul_one,line_one _ _ l0] at d
  have sd:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul gn nz] at sd
  have le:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have ce:=natDegree_mul_le (p:=S.e^33) (q:=C (l.coeff 1)*A)
  rw[natDegree_pow] at ce
  have cc:=natDegree_mul_le (p:=C (l.coeff 1)) (q:=A)
  rw[natDegree_C] at cc
  have lt:S.e.natDegree<p.natDegree:=by omega
  have dp:=sharper76 _ _ _ _ f.ej f.high lt
  have bo:S.e.natDegree≤1917:=by
   by_contra! h
   have pm:p.natDegree≤1982:=by omega
   omega
  by_cases hi:S.e.natDegree<1900
  ·omega
  have pm:p.natDegree≤1982:=by omega
  omega
 intro i lt
 have t:=tc i lt
 rw[beam_one,tz,zero_mul,zero_mul,line_one _ _ l0] at t
 have eq:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr l1) an)
 have d:=rs i lt
 rw[eq,mul_zero] at d
 exact sub_eq_zero.mp d

private theorem jet32x76 (b c : F[X]) :
 (jet (b^32*c)).coeff 32 = b^32*(jet c).coeff 32 + (b.derivative)^32*c:=by
 obtain ⟨q,hq⟩:=jet_freeze b
 have co:(jet (b^32)).coeff 32=(b.derivative)^32:=by
  have hh:(jet b^(2^5)).coeff (1*2^5)=(jet b).coeff 1^(2^5):=by
   rw[←map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
  rw[jet_pow]
  rw[jet_coeff,hasseDeriv_one] at hh
  exact hh
 rw[hq,coeff_add,coeff_X_pow_mul',coeff_C,if_neg (by decide),if_pos le_rfl,Nat.sub_self,zero_add] at co
 rw[jet_mul,hq,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
  coeff_mul]
 simp [co,jet_zero]

private theorem absurd76 {H h e p J A B:F[X]} (high:AddPoly h) (ej:J=h*e+p)
 (dh:H.derivative.natDegree=0) (ee:e.natDegree=0) (db:B.natDegree=0) (an:A≠0)
 (en:e≠0) (pd:p.natDegree=2016) (da:A.natDegree=1024)
 (wd:(J*e).derivative.natDegree=1024)
 (sm:(H^32*(e*B)+p^32*A).natDegree=2016):False:=by
 have dp:p.derivative.natDegree=1024:=by
  have de:e.derivative=0:=derivative_of_natDegree_zero ee
  rw[ej,derivative_mul,de,mul_zero,add_zero,derivative_add,derivative_mul,
    de,mul_zero,add_zero] at wd
  have ne0:h.derivative*e+p.derivative≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at wd;omega
  rw[natDegree_mul ne0 en,ee,add_zero] at wd
  have dx:=natDegree_mul_le (p:=h.derivative) (q:=e)
  rw[dk76 high,ee] at dx
  have ne:(h.derivative*e).natDegree≠p.derivative.natDegree:=by
   have g:=natDegree_add_le (h.derivative*e) (p.derivative)
   omega
  rw[A73.dom67 ne] at wd
  omega
 have eb:(e*B).natDegree=0:=by have:=natDegree_mul_le (p:=e) (q:=B);omega
 have zb:(jet (e*B)).coeff 32=0:=by rw[jet_coeff,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
 have bd:=Small.jetS (H^32*(e*B)+p^32*A) 32
 rw[sm,jet_add,coeff_add,jet32x76,jet32x76,zb,mul_zero,zero_add] at bd
 have h0:((H.derivative)^32*(e*B)).natDegree=0:=by
  have le:=natDegree_mul_le (p:=H.derivative^32) (q:=e*B)
  rw[natDegree_pow,dh,eb] at le
  omega
 have h1:((p.derivative)^32*A).natDegree=33792:=by
  have pn:p.derivative≠0:=by intro z;rw[z,natDegree_zero] at dp;omega
  rw[natDegree_mul (pow_ne_zero _ pn) an,natDegree_pow,dp,da]
 have h2:(p^32*(jet A).coeff 32).natDegree=0 ∨ 64512≤(p^32*(jet A).coeff 32).natDegree:=by
  by_cases z:(jet A).coeff 32=0
  ·left;rw[z,mul_zero,natDegree_zero]
  have pn:p≠0:=by intro n;rw[n,natDegree_zero] at pd;omega
  right
  rw[natDegree_mul (pow_ne_zero _ pn) z,natDegree_pow,pd]
  omega
 have h3:=A73.dom67 (p:=p^32*(jet A).coeff 32) (q:=p.derivative^32*A) (by omega)
 rw[A73.dom67 (by omega),h3] at bd
 omega


private theorem impossible76 {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
    (l1:l.coeff 1≠0) (dl:l.natDegree=16) (hs:∃y H:F[X], h=y+H^32 ∧ y.natDegree=16 ∧ H.derivative.natDegree=0)
    (jj:S.J=G*A) (gg:S.U=G*B) (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0)
    (wn:(S.J*S.e).derivative≠0)
    (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (hi:S.U.natDegree+S.e.natDegree≤65350)
    (ch:30*A.natDegree ≤31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree ≤ S.e.natDegree+max S.e.natDegree p.natDegree) : False := by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have ex:=full76 f l1 jj gg ab gn an bn wn cost hi ch wd
 have ex1:=ex 1 (by decide)
 rw[beam_one,line_one _ _ (lin_zero f.low)] at ex1
 have cop:IsCoprime B S.e :=
  (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len]; exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply ab.symm.dvd_of_dvd_mul_right
  apply (show IsCoprime B (S.e^33) from cop.pow_right).dvd_of_dvd_mul_left
  rw[←ex1]
  exact dvd_mul_left _ _
 have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
 have db:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv cn
  rw[natDegree_C] at g
  omega
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 have rel (i:ℕ) (hi:i<32) := residue75 jj gg uu f.low gn i hi (ex i hi)
 have sa:=still75_of_rel ac (fun i _ hi=>rel i hi)
 have st:=still75_of_rel ac.symm (fun i _ hi=>(rel i hi).symm)
 have ma:=sa.mod32
 have mt:=st.mod32
 rw[natDegree_mul f.en bn] at mt
 have sep:=congrArg natDegree ex1
 rw[natDegree_mul wn bn,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn an),natDegree_pow,natDegree_mul cn an,natDegree_C,db] at sep
 have ey:S.e.natDegree=0 ∨ S.e.natDegree=32:=by omega
 obtain ⟨y,H,hh,dy,dh⟩:=hs
 have r:=((stillpow75 H).mul st).add ((stillpow75 p).mul sa)
 have md:=r.mod32
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,gg];ring
  rw[f.ej,hh,uu,add_mul,add_mul _ _ A] at t
  exact t
 have de:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je + (p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) an),natDegree_mul (pow_ne_zero _ f.en) an,
   natDegree_pow,dl];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en bn),natDegree_mul f.en bn,db,dy];omega
 have d0:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.dom67 (by omega),lp,yp];omega
 have d1:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn bn,db,add_zero]
 have d2:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[de,A73.dom67 (by omega),d1,d0]
 rw[d2] at md
 have ee:S.e.natDegree=0:=by omega
 exact absurd76 f.high f.ej dh ee db an f.en (by omega) (by omega) (by omega) (by omega)

theorem uBkn {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (dl:l.natDegree=16) (hs:∃y H:F[X], h=y+H^32 ∧ y.natDegree=16 ∧ H.derivative.natDegree=0)
    (hi:S.U.natDegree+S.e.natDegree≤65350) : Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=uDdY S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine ⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra hp
  have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have ch:=common S.J S.e S.U h l p G A B jj gg uu f.low f.ej f.high gn an ab wn l1 cost
  have wd:=uApm S.J S.e 1 h p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  exact impossible76 f l1 dl hs jj gg ab gn an bn wn cost hi ch wd
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]

section
set_option maxHeartbeats 3600000
variable {A P l V z T D:F[X]}

private theorem triple78 (a b:F[X]) (an:A≠0) :
    ∃ d V T D i j k:F[X],d≠0 ∧ A=d*V ∧ b=d*T ∧ a=d*D ∧
       V*i+T*j+D*k=1 := by
  obtain ⟨g,v,t,x,y,gn,ha,hb,_,hg⟩:=uDdY A b an
  obtain ⟨d,r,q,m,n,dn,hr,hq,_,hd⟩:=uDdY g a gn
  refine ⟨d,r*v,r*t,q,x*m,y*m,n,dn,by rw[ha,hr,mul_assoc],by rw[hb,hr,mul_assoc],hq,?_⟩
  rw[ha,hb] at hg
  rw[hg,hq] at hd
  apply mul_left_cancel₀ dn
  rw[hr] at hd
  linear_combination -hd

private theorem redCoprime78 (vv:V^32=A*z) (eq:l*T^32+D^32=P*z)
    (i j k:F[X]) (bez:V*i+T*j+D*k=1) : IsCoprime z T := by
  have h:V^32*i^32+T^32*j^32+D^32*k^32=1:=by
    have t:=congrArg (fun w:F[X]=>w^32) bez
    rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
       mul_pow,mul_pow,mul_pow,one_pow] at t
    exact t
  rw[vv,show D^32=P*z-l*T^32 by linear_combination eq] at h
  refine ⟨A*i^32+P*k^32,T^31*(j^32-l*k^32),?_⟩
  linear_combination h

private theorem splitDiff78 (add:AddPoly l) (eq:l*T^32+D^32=P*z) :
    (P*z).derivative=C (l.coeff 1)*T^32 := by
  have d32 (x:F[X]):(x^32).derivative=0:=by
    rw[show (32:ℕ)=16+16 by decide,pow_add,derivative_mul,mul_comm]
    exact CharTwo.add_self_eq_zero _
  have dl:l.derivative=C (l.coeff 1):=by
    have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (jet_lin add)
    simp only[jet_coeff,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
    exact hh
  rw[←eq,derivative_add,derivative_mul,dl,d32,d32,mul_zero,add_zero,add_zero]

private theorem redFactor78 (add:AddPoly l) (l1:l.coeff 1≠0) (vv:V^32=A*z)
    (eq:l*T^32+D^32=P*z) (ct:IsCoprime z T) : z ∣ V := by
  have cp:IsCoprime z (C (l.coeff 1)):=by
    refine ⟨0,C ((l.coeff 1)⁻¹),?_⟩
    rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ l1,map_one]
  have cd:IsCoprime z (P*z).derivative:=by
    rw[splitDiff78 add eq]
    exact cp.mul_right ct.pow_right
  rw[derivative_mul] at cd
  have sep:z.Separable:=by
    rw[separable_def]
    exact cd.of_mul_add_right_right.of_mul_right_right
  apply (sep.squarefree.dvd_pow_iff_dvd (by decide : (32:ℕ)≠0)).mp
  rw[vv]
  exact dvd_mul_left _ _

private theorem reduce78 (add:AddPoly l) (l1:l.coeff 1≠0) (an:A≠0)
    (ac:IsCoprime A P) (a b:F[X]) (raw:P*A^31=l*b^32+a^32) :
    ∃ z S T D:F[X],z≠0 ∧ S≠0 ∧ z*S ∣ A ∧ (z*S)^32=A*z ∧
       l*T^32+D^32=P*z ∧ IsCoprime z T := by
  obtain ⟨d,V,T,D,i,j,k,dn,ha,hb,hc,bez⟩:=triple78 a b an
  have vn:V≠0:=by intro h;rw[ha,h,mul_zero] at an;contradiction
  have h:P*V^32=A*(l*T^32+D^32):=by
    apply mul_left_cancel₀ (pow_ne_zero 32 dn)
    calc
      _=A*(P*A^31):=by rw[ha];ring
      _=_:=by rw[raw,hb,hc];ring
  obtain ⟨z,vv⟩:=ac.dvd_of_dvd_mul_left (show A ∣ P*V^32 by rw[h];exact dvd_mul_right _ _)
  have zn:z≠0:=by intro hz;rw[hz,mul_zero] at vv;exact pow_ne_zero _ vn vv
  have eq:l*T^32+D^32=P*z:=by
    apply mul_left_cancel₀ an
    rw[←h,vv,mul_left_comm]
  have ct:=redCoprime78 vv eq i j k bez
  obtain ⟨S,vs⟩:=redFactor78 add l1 vv eq ct
  have sn:S≠0:=by intro hz;rw[hz,mul_zero] at vs;exact vn vs
  exact ⟨z,S,T,D,zn,sn,by rw[←vs,ha];exact dvd_mul_left _ _,by rw[←vs,vv],eq,ct⟩
end
section
set_option maxHeartbeats 2200000
variable {P Q l K U T:F[X]}

private theorem hTwo78 (p q:F[X]):
    hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem wedge78 (l1:l.coeff 1≠0) (p0:P=U*T) (q0:Q=U*K)
    (ep:C (l.coeff 1)*(jet P).coeff 2=C (l.coeff 2)*P.derivative)
    (eq:C (l.coeff 1)*(jet Q).coeff 2=C (l.coeff 2)*Q.derivative) :
    U ∣ C (l.coeff 1)*(P.derivative*(K*T).derivative) := by
  rw[p0,jet_coeff,hTwo78,derivative_mul] at ep
  rw[q0,jet_coeff,hTwo78,derivative_mul] at eq
  let W:=K.derivative*T-T.derivative*K
  have dw:(K*T).derivative=W:=by
    dsimp only[W]
    rw[derivative_mul]
    linear_combination (K*T.derivative)*CharTwo.two_eq_zero (R:=F[X])
  have part:U ∣ C (l.coeff 1)*U.derivative*W:=by
    refine ⟨C (l.coeff 2)*W-C (l.coeff 1)*(T*hasseDeriv 2 K-K*hasseDeriv 2 T),?_⟩
    dsimp only[W]
    linear_combination T*eq-K*ep
  obtain ⟨b,hb⟩:=part
  refine ⟨T*b+C (l.coeff 1)*T.derivative*W,?_⟩
  rw[dw,p0,derivative_mul]
  linear_combination T*hb

private theorem twiceDiff79 (p:F[X]) : p.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  ·have h:((n+1+1:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
  ·have h:((n+1:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]

private theorem repeatFactor79 {B S H:F[X]} (sep:B.Separable) (bs:IsCoprime B S)
    (hd:H.derivative=0) (div:B*S^31 ∣ H) : B*S^31*B ∣ H:=by
  obtain ⟨V,hv⟩:=div
  have bd:IsCoprime B B.derivative:=(separable_def _).mp sep
  have dv:B ∣ B.derivative*(S^31*V):=by
    rw[hv,mul_assoc,derivative_mul] at hd
    exact ⟨-(S^31*V).derivative,by linear_combination hd⟩
  have ds:IsCoprime B (S^31):=bs.pow_right
  obtain ⟨c,hc⟩:=ds.dvd_of_dvd_mul_left (bd.dvd_of_dvd_mul_left dv)
  exact ⟨c,by rw[hv,hc,←mul_assoc (B*S^31) B c]⟩

private theorem steep78 {B S:F[X]} (un:U≠0) (bn:B≠0) (us:U=B*S^31)
    (sep:B.Separable) (bs:IsCoprime B S) (l1:l.coeff 1≠0) (p0:P=U*T) (q0:Q=U*K)
    (ep:C (l.coeff 1)*(jet P).coeff 2=C (l.coeff 2)*P.derivative)
    (eq:C (l.coeff 1)*(jet Q).coeff 2=C (l.coeff 2)*Q.derivative)
    (pn:P.derivative≠0) (wn:(K*T).derivative≠0)
    (sm:P.derivative.natDegree+K.natDegree+T.natDegree<U.natDegree+B.natDegree) : False := by
  have dv:U*B ∣ C (l.coeff 1)*(P.derivative*(K*T).derivative):=by
    have w:=wedge78 l1 p0 q0 ep eq
    rw[us] at w ⊢
    refine repeatFactor79 sep bs ?_ w
    rw[derivative_mul,derivative_C,zero_mul,zero_add,derivative_mul (f:=P.derivative),
      twiceDiff79,twiceDiff79,zero_mul,mul_zero,add_zero,mul_zero]
  have low:=natDegree_le_of_dvd dv (mul_ne_zero (C_ne_zero.mpr l1) (mul_ne_zero pn wn))
  rw[natDegree_mul un bn,natDegree_mul (C_ne_zero.mpr l1) (mul_ne_zero pn wn),natDegree_C,
     natDegree_mul pn wn] at low
  have up:=(natDegree_derivative_le (K*T)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  omega

private theorem ratioDiff78 {J e K T H d:F[X]}
    (eq:J*T=H^32*(e*T)+e*K+d)
    (tn:T≠0) (wn:(J*e).derivative≠0)
    (sm:d.natDegree+e.natDegree<(J*e).derivative.natDegree) :
    (K*T).derivative≠0 := by
  intro h
  have dd:(J*e).derivative*T^2=(d*(e*T)).derivative:=by
    have hh:J*e*T^2=H^32*(e*T)^2+e^2*(K*T)+d*(e*T):=by
      linear_combination (e*T)*eq
    have ds (p:F[X]):(p^2).derivative=0:=by
      rw[pow_two,derivative_mul,mul_comm]
      exact CharTwo.add_self_eq_zero _
    have di:=congrArg derivative hh
    rw[derivative_mul,ds,mul_zero,add_zero,derivative_add,derivative_add,
       derivative_mul (f:=H^32),A73.u0E,ds,zero_mul,mul_zero,add_zero,derivative_mul (f:=e^2),ds,h,
       zero_mul,mul_zero,add_zero,zero_add,zero_add] at di
    exact di
  have h1:=(natDegree_derivative_le (d*(e*T))).trans (Nat.sub_le _ _)
  rw[←dd,natDegree_mul wn (pow_ne_zero _ tn),natDegree_pow] at h1
  have h2:=h1.trans natDegree_mul_le
  have h3:=natDegree_mul_le (p:=e) (q:=T)
  omega
end
section
set_option maxHeartbeats 3600000
variable {l P Q S T D U B E N:F[X]}

private theorem der30x78 (a:F[X]) : (a^30).derivative=0:=by
  rw[show (30:ℕ)=15+15 by decide,pow_add,derivative_mul,mul_comm]
  exact CharTwo.add_self_eq_zero _

private theorem asJet78 (add:AddPoly l) (sn:S≠0)
    (tc:∀ i:ℕ,i<32 → (beam P S 1).coeff i*(line l S).coeff 1=
        (beam P S 1).coeff 1*(line l S).coeff i) :
    ∀ i:ℕ,0 < i → i<32 → C (l.coeff 1)*(jet (P*S^31)).coeff i=
        C (l.coeff i)*(P*S^31).derivative := by
  have dd:(P*S^31).derivative=(P*S).derivative*S^30:=by
    rw[show P*S^31=P*S*S^30 by ring,derivative_mul,der30x78,mul_zero,add_zero]
  intro i hi lo
  rw[dd]
  exact scalarJet78 add sn tc i hi lo

private theorem crossJet78 (l1:l.coeff 1≠0)
    (tc:∀ i:ℕ,0 < i → i<32 → C (l.coeff 1)*(jet P).coeff i=C (l.coeff i)*P.derivative) :
    C (l.coeff 16)*(jet P).coeff 8=C (l.coeff 8)*(jet P).coeff 16 := by
  apply mul_left_cancel₀ (C_ne_zero.mpr l1)
  rw[mul_left_comm,tc 8 (by decide) (by decide),mul_left_comm (C (l.coeff 1)),
      tc 16 (by decide) (by decide),mul_left_comm]

private theorem profile278 [PerfectRing F 2] (add:AddPoly l) (dl:l.natDegree=16) (l1:l.coeff 1≠0)
    (sn:S≠0)
    (tc:∀ i:ℕ,i<32 → (beam P S 1).coeff i*(line l S).coeff 1=
        (beam P S 1).coeff 1*(line l S).coeff i) :
    (P*S^31).natDegree%32=0 ∨ (P*S^31).natDegree%32=16 := by
  obtain ⟨a,b,h⟩:=stillSplit78 add l1 sn tc
  by_cases bn:b=0
  ·left
   rw[h,bn,zero_pow (by decide : (32:ℕ)≠0),mul_zero,zero_add,natDegree_pow]
   omega
  have ln:l≠0:=by intro hz;rw[hz,natDegree_zero] at dl;omega
  have he:(l*b^32).natDegree=16+32*b.natDegree:=by
    rw[natDegree_mul ln (pow_ne_zero _ bn),dl,natDegree_pow]
  rw[h,A73.dom67 (by rw[he,natDegree_pow];omega),he,natDegree_pow]
  omega

private theorem lowDiff78 (add:AddPoly l) (l1:l.coeff 1≠0)
    (eq:E=N^32*P+S*(l*T^32+D^32))
    (dn:N.natDegree=64) (sn:S≠0) (tn:T≠0) (hd:(P*S^31).derivative≠0) :
    2048+(P*S^31).derivative.natDegree≤
       max (E.natDegree+31*S.natDegree) (32*S.natDegree+32*T.natDegree) := by
  have nn:N≠0:=by intro hz;rw[hz,natDegree_zero] at dn;omega
  have dl:l.derivative=C (l.coeff 1):=by
    have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (jet_lin add)
    simp only[jet_coeff,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
    exact hh
  have dd:N^32*(P*S^31).derivative=(E*S^31).derivative-S^32*(C (l.coeff 1)*T^32):=by
    have h:E*S^31=N^32*(P*S^31)+S^32*(l*T^32+D^32):=by rw[eq];ring
    rw[h,derivative_add,derivative_mul (f:=N^32),derivative_mul (f:=S^32),
       A73.u0E,A73.u0E,derivative_add,derivative_mul (f:=l),dl,A73.u0E,A73.u0E]
    ring
  have le:=natDegree_sub_le (E*S^31).derivative (S^32*(C (l.coeff 1)*T^32))
  rw[←dd,natDegree_mul (pow_ne_zero _ nn) hd,natDegree_pow,dn,
     natDegree_mul (pow_ne_zero _ sn) (mul_ne_zero (C_ne_zero.mpr l1) (pow_ne_zero _ tn)),
     natDegree_mul (C_ne_zero.mpr l1) (pow_ne_zero _ tn),natDegree_C,natDegree_pow,natDegree_pow] at le
  have el:=(natDegree_derivative_le (E*S^31)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  rw[natDegree_pow] at el
  omega

private theorem height78 (dl:l.natDegree=16)
    (eq:E=N^32*P+S*(l*T^32+D^32)) (dn:N.natDegree=64) (sn:S≠0)
    (tn:T≠0) (pn:P≠0) (small:E.natDegree<2048) :
    2048+P.natDegree=S.natDegree+max (16+32*T.natDegree) (32*D.natDegree) := by
  have nn:N≠0:=by intro hz;rw[hz,natDegree_zero] at dn;omega
  have ln:l≠0:=by intro hz;rw[hz,natDegree_zero] at dl;omega
  have dl0:(l*T^32).natDegree=16+32*T.natDegree:=by
    rw[natDegree_mul ln (pow_ne_zero _ tn),dl,natDegree_pow]
  have hl:(l*T^32+D^32).natDegree=max (16+32*T.natDegree) (32*D.natDegree):=by
    rw[A73.dom67 (by rw[dl0,natDegree_pow];omega),dl0,natDegree_pow]
  have hn:l*T^32+D^32≠0:=by intro hz;rw[hz,natDegree_zero] at hl;omega
  have np:(N^32*P).natDegree=2048+P.natDegree:=by
    rw[natDegree_mul (pow_ne_zero _ nn) pn,natDegree_pow,dn]
  by_contra h
  rw[eq,A73.dom67 (by rw[np,natDegree_mul sn hn,hl];exact h),np] at small
  omega
end
section
set_option maxHeartbeats 5000000
variable {D l y T B S E N K e z:F[X]}

private theorem forceFlat78 (sep:B.Separable) (bs:IsCoprime B S) (al:AddPoly l) (ay:AddPoly y)
    (l1:l.coeff 1≠0) (dl:l.natDegree=16) (dy:y.natDegree=16) (dn:N.natDegree=64)
    (det:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8)
    (sn:S≠0) (tn:T≠0) (bn:B≠0)
    (ke:K=D+y*T) (kw:(K*T).derivative≠0)
    (dd:D.natDegree≤108)
    (ee:E=N^32*(B*T)+S*(l*T^32+D^32))
    (de:E.natDegree≤1510)
    (tc:∀ i:ℕ,i<32 → (beam (B*T) S 1).coeff i*(line l S).coeff 1=
        (beam (B*T) S 1).coeff 1*(line l S).coeff i)
    (tq:∀ i:ℕ,i<32 → (beam (B*K) S 1).coeff i*(line l S).coeff 1=
        (beam (B*K) S 1).coeff 1*(line l S).coeff i) :
    (B*T*S^31).derivative=0 := by
  by_contra pn
  have hp:0<(B*T*S^31).natDegree:=Nat.pos_of_ne_zero (fun h=>pn (derivative_of_natDegree_zero h))
  have sp:=asJet78 al sn tc
  have sq:=asJet78 al sn tq
  let U:=B*S^31
  have un:U≠0:=mul_ne_zero bn (pow_ne_zero _ sn)
  have p0:B*T*S^31=U*T:=by dsimp only[U];ring
  have q0:B*K*S^31=U*K:=by dsimp only[U];ring
  by_cases lt:D.natDegree<T.natDegree+8
  ·have hd:B*K*S^31=U*D+y*(B*T*S^31):=by rw[q0,ke,p0];ring
   exact short78 ay hp p0 un tn hd lt det (crossJet78 l1 sp) (crossJet78 l1 sq)
  have hs:=height78 dl ee dn sn tn (mul_ne_zero bn tn) (by omega)
  have hd:=lowDiff78 al l1 ee dn sn tn pn
  refine steep78 un bn (show U=B*S^31 from rfl) sep bs l1 p0 q0 (sp 2 (by decide) (by decide)) (sq 2 (by decide) (by decide)) pn kw ?_
  have k0:K.natDegree≤max D.natDegree (y.natDegree+T.natDegree):=by
    rw[ke]
    exact (natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le)
  rw[natDegree_mul bn tn] at hs
  have ud:U.natDegree=B.natDegree+31*S.natDegree:=by
    dsimp only [U]
    rw[natDegree_mul bn (pow_ne_zero _ sn),natDegree_pow]
  omega

private theorem forceConst78 (cop:IsCoprime B e) (bs:IsCoprime B S) (bz:IsCoprime B z)
    (sep:B.Separable) (zero:(B*T*S^31).derivative=0)
    (dc:(e*B*z).derivative=C (l.coeff 1)*T^32) : B.natDegree=0 := by
  have bd:IsCoprime B B.derivative:=(separable_def _).mp sep
  have ct:IsCoprime B T:=by
    have cp:IsCoprime B (C (l.coeff 1)*T^32):=by
      rw[←dc,show e*B*z=B*(e*z) by ring,derivative_mul]
      obtain ⟨i,j,h⟩:=bd.mul_right (cop.mul_right bz)
      refine ⟨i-j*(e*z).derivative,j,?_⟩
      linear_combination h
    exact (IsCoprime.pow_right_iff (by decide : 0 < (32:ℕ))).mp cp.of_mul_right_right
  have dv:B ∣ B.derivative*(T*S^31):=by
    rw[mul_assoc,derivative_mul] at zero
    exact ⟨-(T*S^31).derivative,by linear_combination zero⟩
  exact natDegree_eq_zero_of_isUnit (bd.isUnit_of_dvd
    ((ct.mul_right bs.pow_right).dvd_of_dvd_mul_right dv))

private theorem forceDegrees78 [PerfectRing F 2] (al:AddPoly l) (l1:l.coeff 1≠0)
    (dl:l.natDegree=16) (dy:y.natDegree=16) (dn:N.natDegree=64)
    (sn:S≠0) (tn:T≠0) (bn:B≠0)
    (ke:K=D+y*T)
    (sb:S.natDegree≤132) (db:B.natDegree=0) (de:E.natDegree≤max 84 (16+T.natDegree))
    (ee:E=N^32*(B*T)+S*(l*T^32+D^32)) (te:T.natDegree≤108)
    (tq:∀ i:ℕ,i<32 → (beam (B*K) S 1).coeff i*(line l S).coeff 1=
        (beam (B*K) S 1).coeff 1*(line l S).coeff i)
    (zero:(B*T*S^31).derivative=0) :
    S.natDegree=0 ∧ T.natDegree=0 ∧ D.natDegree=64 := by
  have d0:(B*T*S).derivative=0:=by
    rw[show B*T*S^31=(B*T*S)*S^30 by ring,derivative_mul,der30x78,mul_zero,add_zero] at zero
    exact (mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ sn)
  have a:=liftFlat78 rfl al ee l1 sn tn d0
  have h:=height78 dl ee dn sn tn (mul_ne_zero bn tn) (by omega)
  rw[natDegree_mul bn tn] at h
  have k0:K.natDegree=D.natDegree:=by
    have ht:=natDegree_mul_le (p:=y) (q:=T)
    rw[ke,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  have kn:K≠0:=by intro hz;rw[hz,natDegree_zero] at k0;omega
  have d:=profile278 al dl l1 sn tq
  rw[natDegree_mul (mul_ne_zero bn kn) (pow_ne_zero _ sn),natDegree_mul bn kn,natDegree_pow,k0] at d
  have td : T.natDegree=0 ∨ T.natDegree=1 ∨ T.natDegree=2 := by omega
  have dd : D.natDegree=62 ∨ D.natDegree=63 ∨ D.natDegree=64 := by omega
  have sh : 2048+T.natDegree=S.natDegree+32*D.natDegree := by omega
  have sd : S.natDegree=2048+T.natDegree-32*D.natDegree := by omega
  rw [db,zero_add,sd] at d
  clear h a de
  rcases td with t0|t0|t0 <;> rcases dd with d1|d1|d1 <;>
    rw [t0,d1] at d <;> norm_num at d <;> omega
end
section
set_option maxHeartbeats 3600000
open ProximityPrize.SubmissionBinaryLower.Coeff78

private def delta78 (a b c d f g x y z:F) : F :=
  a*(f*z-g*y)-b*(d*z-g*x)+c*(d*y-f*x)

private theorem deltaMap78 (η:BF64 →+* F) (a b c d f g x y z:BF64) :
    delta78 (η a) (η b) (η c) (η d) (η f) (η g) (η x) (η y) (η z)=η (det a b c d f g x y z) := by
  simp only[delta78,det,CharTwo.sub_eq_add,map_add,map_mul]

private theorem detShort78 (η:BF64 →+* F) :
    η a1*η b2≠η a2*η b1 := by
  intro h
  have hz:=congrArg η delta2
  rw[map_add,map_mul,map_mul,mul_comm (η b1),h,CharTwo.add_self_eq_zero] at hz
  exact ((map_ne_zero_iff η η.injective).mpr flags.1) hz.symm

private theorem detFlat78 (η:BF64 →+* F) {t u v:F} (tn:t≠0)
    (h0:t*η a0+u*η b0+v*η c0=0)
    (h1:t*η a1+u*η b1+v*η c1=0)
    (h2:t*η a2+u*η b2+v*η c2=0) : False := by
  have hz:t*delta78 (η a0) (η b0) (η c0) (η a1) (η b1) (η c1) (η a2) (η b2) (η c2)=0:=by
    unfold delta78
    linear_combination (η b1*η c2-η b2*η c1)*h0 + (η b2*η c0-η b0*η c2)*h1 +
      (η b0*η c1-η b1*η c0)*h2
  rw[deltaMap78,delta3] at hz
  exact mul_ne_zero tn ((map_ne_zero_iff η η.injective).mpr flags.2.1) hz

private theorem detZero78 (η:BF64 →+* F) {u v:F}
    (h0:η d0=u*η a0+u^33*η b0+v*η c0)
    (h1:η d1=u*η a1+u^33*η b1+v*η c1)
    (h2:η d2=u*η a2+u^33*η b2+v*η c2) : False := by
  let w:=η (e 7809581810461514349)
  have h3:η (det a0 b0 c0 a1 b1 c1 a2 b2 c2)=w:=congrArg η delta3
  have hl:η (e 14575842679936056251)=u*w:=by
    rw[←left3,←h3,←deltaMap78,←deltaMap78,h0,h1,h2]
    unfold delta78
    ring
  have hr:η (e 17900466663577017690)=u^33*w:=by
    rw[←right3,←h3,←deltaMap78,←deltaMap78,h0,h1,h2]
    unfold delta78
    ring
  apply flags.2.2
  apply η.injective
  rw[map_mul,map_pow,map_mul,map_pow,hr,hl]
  dsimp only[w]
  ring
end
section
set_option maxHeartbeats 5000000
open ProximityPrize.SubmissionBinaryLower.Coeff78 ucw
variable {l h p:F[X]}

private theorem cPow78 (p:F[X]) (n:ℕ) :
    (p^32).coeff (n*32)=(p.coeff n)^32:=by
  rw[show (32:ℕ)=2^5 by decide,←map_iterateFrobenius_expand 2,coeff_map,
     coeff_expand_mul (by positivity),iterateFrobenius_def]

private theorem cSmall78 (p:F[X]) (n:ℕ) (lo:0<n) (hi:n<32) :
    (p^32).coeff n=0:=by
  rw[show (32:ℕ)=2^5 by decide,←map_iterateFrobenius_expand 2,coeff_map,
     coeff_expand (by positivity),if_neg (by norm_num;omega),map_zero]

private theorem cRow78 (μ:F) (nz:μ≠0) (eq:h+p=C μ*(l+p^32))
    (dl:l.natDegree=16) (dp:p.natDegree≤2048) (n:ℕ) (lo:4≤n) (hi:n<32) :
    (h.coeff (n*32))^32=μ^32*(h.coeff n)^1024+(μ^32)^33*(l.coeff n)^1024+
      μ⁻¹*h.coeff (n*32*32) := by
  have row (k:ℕ):p.coeff k=h.coeff k+μ*(l.coeff k+(p^32).coeff k):=by
    have e:=congrArg (fun v:F[X]=>v.coeff k) eq
    rw[coeff_add,coeff_C_mul,coeff_add] at e
    rw[add_comm] at e
    exact (CharTwo.add_eq_iff_eq_add.mp e).trans (add_comm _ _)
  have r0:=row n
  rw[cSmall78 p n (by omega) hi,add_zero] at r0
  have r1:=row (n*32)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree<n*32),zero_add,cPow78,r0] at r1
  have r2:=row (n*32*32)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree<n*32*32),
    coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree<n*32*32),zero_add,cPow78] at r2
  rw[CharTwo.add_eq_zero.mp r2.symm,←mul_assoc,inv_mul_cancel₀ nz,one_mul,r1]
  have frob (a b:F) : (a+b)^32=a^32+b^32 := by
    rw[show (32:ℕ)=2^5 by decide, add_pow_char_pow _ _ 2]
  simp only [frob, mul_pow]
  have hh:=CharTwo.two_eq_zero (R:=F)
  linear_combination -(μ^32*(h.coeff n)^1024+(μ^32)^33*(l.coeff n)^1024)*hh

private theorem constStop78 (η:BF64 →+* F) (μ:F) (nz:μ≠0)
    (eq:linear η high3+p=C μ*(linear η low3+p^32))
    (dp:p.natDegree≤2048) : False := by
  let φ:BF64 →+* F := (iterateFrobenius F 2 10).comp η
  have hφ (x:BF64):φ x=(η x)^1024:=by
    dsimp only[φ,RingHom.comp_apply]
    rw[iterateFrobenius_def]
    <;>rfl
  have rows (j:ℕ) (lo:2≤j) (hi:j≤4) (a b c d:BF64)
      (ha:atIndex high3 j=a) (hb:atIndex low3 j=b)
      (hc:c^1024=atIndex high3 (j+10)) (hd:d^32=atIndex high3 (j+5)) :
      φ d=μ^32*φ a+(μ^32)^33*φ b+μ⁻¹*φ c:=by
    have r:=cRow78 μ nz eq (A73.unt η).dl dp (2^j)
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo)
      (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show j<5 by omega))
    rw[show (2:ℕ)^j*32*32=2^(j+10) by rw[pow_add];ring,
       show (2:ℕ)^j*32=2^(j+5) by rw[pow_add];ring,
       uek,uek,uek,uek,ha,hb,←hc,←hd,map_pow,map_pow] at r
    rw[hφ,hφ,hφ,hφ]
    rw[←pow_mul] at r
    exact r
  apply detZero78 φ (u:=μ^32) (v:=μ⁻¹)
  ·exact rows 2 (by decide) (by decide) a0 b0 c0 d0 rfl rfl (by decide +kernel) (by decide +kernel)
  ·exact rows 3 (by decide) (by decide) a1 b1 c1 d1 rfl rfl (by decide +kernel) (by decide +kernel)
  ·exact rows 4 (by decide) (by decide) a2 b2 c2 d2 rfl rfl (by decide +kernel) (by decide +kernel)
end
section
set_option maxHeartbeats 3500000
variable {l y E D H B K e p:F[X]}

private theorem jetAffine78 (a:F[X]) (d:a.natDegree≤1) :
    jet a=C (C (a.coeff 1))*Polynomial.X+C a := by
  have h:=eq_X_add_C_of_natDegree_le_one d
  have hx:jet (Polynomial.X:F[X])=Polynomial.X+C Polynomial.X := by
    rw[jet,Polynomial.map_X,taylor_X]
    <;>ring
  have hc (u:F) : jet (C u)=C (C u) := by rw[jet,Polynomial.map_C,taylor_C]
  conv => lhs;rw[h,jet_add,jet_mul,hc,hc,hx]
  conv => rhs;rhs;rw[h,map_add,map_mul]
  ring

private theorem jetAffineProduct78 (p E:F[X]) (d:E.natDegree≤1) :
    (jet (p*E)).coeff 17=(jet p).coeff 16*C (E.coeff 1)+(jet p).coeff 17*E:=by
  rw[jet_mul,jetAffine78 E d,mul_add,coeff_add,←mul_assoc,coeff_mul_X,coeff_mul_C,coeff_mul_C]

private theorem jetAddProd78 {h:F[X]} (a:AddPoly h) (v:F[X]) (i:ℕ) (lo:0 < i) (hi:i<32) :
    (jet (h*v^32)).coeff i=C (h.coeff i)*v^32 := by
  obtain ⟨q,hq⟩:=jet_freeze v
  rw[jet_mul,hq,mul_add,mul_left_comm _ (Polynomial.X^32),coeff_add,coeff_X_pow_mul',
     if_neg (by omega),add_zero,coeff_mul_C,jet_lin a,coeff_add,coeff_map,
     coeff_C,if_neg (by omega),add_zero]

private theorem jetConst78 (p B:F[X]) (db:B.natDegree=0) (i:ℕ) :
    (jet (p*B)).coeff i=(jet p).coeff i*B:=by
  have hb:jet B=C B:=by
    rw[eq_C_of_natDegree_eq_zero db,jet,Polynomial.map_C,taylor_C]
  rw[jet_mul,hb,coeff_mul_C]

private theorem linearStop78 (al:AddPoly l) (ay:AddPoly y) (ah:AddPoly H)
    (dl:l.natDegree=16) (dy:y.natDegree=16)
    (dd:D.natDegree=1) (de:E.natDegree=1) (db:B.natDegree=0)
    (dn:e.natDegree=32) (dk:K.natDegree≤64)
    (kp:K=H*E+p*D) (pb:p*B=l*(e*D)^32+y*E^32+K^32) : False := by
  have h (i:ℕ) (hi:0 < i) (lt:i<32) :
      (jet p).coeff i*B=C (l.coeff i)*(e*D)^32+C (y.coeff i)*E^32:=by
    rw[←jetConst78 p B db,pb,jet_add,jet_add,coeff_add,coeff_add,
       jetAddProd78 al _ i hi lt,jetAddProd78 ay _ i hi lt,stillpow75 K i hi lt,add_zero]
  have h17:=h 17 (by decide) (by decide)
  rw[coeff_eq_zero_of_natDegree_lt (by omega : l.natDegree<17),
     coeff_eq_zero_of_natDegree_lt (by omega : y.natDegree<17),
     map_zero,zero_mul,zero_mul,add_zero] at h17
  have h16:=h 16 (by decide) (by decide)
  let V:=C (l.coeff 16)*(e*D)^32*C (D.coeff 1)
  have vn:V.natDegree=1056:=by
    have hn:l.coeff 16≠0:=by
      rw[←dl]
      exact leadingCoeff_ne_zero.mpr (by intro z;rw[z,natDegree_zero] at dl;omega)
    have an:D.coeff 1≠0:=by
      rw[←dd]
      exact leadingCoeff_ne_zero.mpr (by intro z;rw[z,natDegree_zero] at dd;omega)
    have en:e≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
    have nz:D≠0:=by intro z;rw[z,natDegree_zero] at dd;omega
    dsimp only [V]
    rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ (mul_ne_zero en nz))) (C_ne_zero.mpr an),
      natDegree_mul (C_ne_zero.mpr hn) (pow_ne_zero _ (mul_ne_zero en nz)),natDegree_pow,
      natDegree_mul en nz,natDegree_C,natDegree_C,dn,dd]
    <;>norm_num
  have hh:((jet (H*E)).coeff 17*B).natDegree≤1:=by
    rw[jetAffineProduct78 _ _ de.le,jet_lin ah]
    have lh:=natDegree_mul_le (p:=(H.map C+C H).coeff 16) (q:=C (E.coeff 1))
    have rh:=natDegree_mul_le (p:=(H.map C+C H).coeff 17) (q:=E)
    have sm (i:ℕ) (hi:i≠0) : ((H.map C+C H).coeff i).natDegree=0:=by
      rw[coeff_add,coeff_C,if_neg hi,add_zero,coeff_map,natDegree_C]
    apply natDegree_mul_le.trans
    rw[db,add_zero]
    exact (natDegree_add_le _ _).trans (max_le (lh.trans (by rw[natDegree_C];have :=sm 16 (by decide);omega))
       (rh.trans (by have :=sm 17 (by decide);omega)))
  have yy:(C (y.coeff 16)*E^32*C (D.coeff 1)).natDegree≤32:=by
    apply natDegree_mul_le.trans
    rw[natDegree_C,add_zero]
    exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_pow,de] <;> norm_num)
  have kk:((jet K).coeff 17*B).natDegree≤64:=
    natDegree_mul_le.trans (by have :=Small.jetS K 17;omega)
  have v0:V=(jet K).coeff 17*B-(jet (H*E)).coeff 17*B-C (y.coeff 16)*E^32*C (D.coeff 1):=by
    dsimp only [V]
    rw[kp,jet_add,coeff_add,jetAffineProduct78 p D dd.le]
    linear_combination -C (D.coeff 1)*h16 - D*h17
  have lt:V.natDegree≤64:=by
    rw[v0]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le kk (by omega))) (by omega))
  omega
end
section
set_option maxHeartbeats 4800000
open ucw
variable {e p A B:F[X]}

private theorem haltConst78 (η:BF64 →+* F) (db:B.natDegree=0) (bn:B≠0)
    (de:e.natDegree=0) (en:e≠0) (da:A.natDegree=0) (dp:p.natDegree=2048)
    (eq:(linear η high3*e+p)*B=(linear η low3*e^32+p^32)*A) : False := by
  let a:=A.coeff 0
  let b:=B.coeff 0
  let c:=e.coeff 0
  have av:A=C a:=eq_C_of_natDegree_eq_zero da
  have bv:B=C b:=eq_C_of_natDegree_eq_zero db
  have cv:e=C c:=eq_C_of_natDegree_eq_zero de
  have bc:b≠0:=by intro h;rw[bv,h,map_zero] at bn;contradiction
  have ec:c≠0:=by intro h;rw[cv,h,map_zero] at en;contradiction
  let f:=p*C (c⁻¹)
  let μ:=c^32*a/(c*b)
  have sm:C μ*(e*B)=e^32*A:=by
    rw[cv,bv,av,←map_mul,←map_mul,←map_pow,←map_mul]
    exact congrArg C (div_mul_cancel₀ _ (mul_ne_zero ec bc))
  have pe:p=f*e:=by
    dsimp only[f]
    rw[cv,mul_assoc,←map_mul,inv_mul_cancel₀ ec,map_one,mul_one]
  have sh:linear η high3+f=C μ*(linear η low3+f^32):=by
    apply mul_right_cancel₀ (mul_ne_zero en bn)
    rw[mul_right_comm (C μ),sm]
    rw[pe,mul_pow] at eq
    linear_combination eq
  have df:f.natDegree≤2048:=by
    dsimp only[f]
    exact natDegree_mul_le.trans (by rw[natDegree_C,dp])
  by_cases nz:μ=0
  ·rw[nz,map_zero,zero_mul,CharTwo.add_eq_zero] at sh
   have dh:(linear η high3).natDegree=65536:=udv η high3 16 (by decide) (by decide +kernel)
   rw[sh] at dh
   omega
  exact constStop78 η μ nz sh df

private theorem haltLinear78 [PerfectRing F 2] {l y H:F[X]}
    (al:AddPoly l) (ay:AddPoly y) (ah:AddPoly H)
    (dl:l.natDegree=16) (dy:y.natDegree=16)
    (de:e.natDegree=32) (da:A.natDegree=32) (db:B.natDegree=0) (bn:B≠0)
    (en:e≠0) (dp:p.natDegree=2048) (sa:Still75 A) (st:Still75 (e*B))
    (eq:H^32*(e*B)+p^32*A=p*B+(l*(e^32*A)+y*(e*B))) : False := by
  obtain ⟨D,hd⟩:=rootStill78 A sa
  obtain ⟨E,he⟩:=rootStill78 (e*B) st
  have dd:D.natDegree=1:=by rw[hd,natDegree_pow] at da;omega
  have dE:E.natDegree=1:=by
    have n:=congrArg natDegree he
    rw[natDegree_mul en bn,natDegree_pow] at n
    omega
  let K:=H*E+p*D
  have p0:p*B=l*(e*D)^32+y*E^32+K^32:=by
    have k:K^32=H^32*(e*B)+p^32*A:=by
      dsimp only[K]
      rw[he,hd,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow]
    rw[k,eq,mul_pow,←hd,←he,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have top:K.natDegree≤64:=by
    have s:(l*(e*D)^32+y*E^32).natDegree≤1072:=by
      have t:=natDegree_mul_le (p:=e) (q:=D)
      refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
      ·rw[natDegree_pow];omega
      ·rw[natDegree_pow];omega
    have ht:K^32=p*B-(l*(e*D)^32+y*E^32):=by linear_combination -p0
    have u:=natDegree_sub_le (p*B) (l*(e*D)^32+y*E^32)
    rw[←ht,natDegree_pow] at u
    have hb:=natDegree_mul_le (p:=p) (q:=B)
    omega
  exact linearStop78 al ay ah dl dy dd dE db de top rfl p0
end
section
set_option maxHeartbeats 5100000
open ProximityPrize.SubmissionBinaryLower.Coeff78 ucw
variable {B S T D N Ydeg78 E K l:F[X]}

private theorem firstCoeff78 (p:F[X]) (i:ℕ) :
    ((jet p).coeff i).coeff 0=p.coeff i:=by
  rw[jet_coeff,hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul]

private theorem cancelCoeff78 (l K V Q:F[X]) (n:ℕ)
    (vn:V≠0) (dv:V.natDegree=0) (q:Q=K*V)
    (t:C (l.coeff 1)*(jet Q).coeff n=C (l.coeff n)*Q.derivative) :
    l.coeff 1*K.coeff n=l.coeff n*K.coeff 1:=by
  subst Q
  have dj:(K*V).derivative=(jet (K*V)).coeff 1:=by rw[jet_coeff,hasseDeriv_one]
  rw[dj,jetConst78 K V dv n,jetConst78 K V dv 1,←mul_assoc,←mul_assoc] at t
  have eq:C (l.coeff 1)*(jet K).coeff n=C (l.coeff n)*(jet K).coeff 1:=
    mul_right_cancel₀ vn t
  have c:=congrArg (fun v:F[X]=>v.coeff 0) eq
  rw[coeff_C_mul,coeff_C_mul,firstCoeff78,firstCoeff78] at c
  exact c

private theorem flatRow78 (al:AddPoly l) (sn:S≠0) (bn:B≠0)
    (ds:S.natDegree=0) (db:B.natDegree=0)
    (tc:∀ i:ℕ,i<32 → (beam (B*K) S 1).coeff i*(line l S).coeff 1=
        (beam (B*K) S 1).coeff 1*(line l S).coeff i)
    (n:ℕ) (lo:0<n) (hi:n<32) :
    l.coeff 1*K.coeff n=l.coeff n*K.coeff 1:=by
  apply cancelCoeff78 l K (B*S^31) (B*K*S^31) n
  ·exact mul_ne_zero bn (pow_ne_zero _ sn)
  ·rw[natDegree_mul bn (pow_ne_zero _ sn),db,natDegree_pow,ds,Nat.mul_zero,Nat.add_zero]
  ·rw[mul_comm B K,mul_assoc]
  ·exact asJet78 (P:=B*K) al sn tc n lo hi

private theorem flatCoeff78 (dl:l.natDegree=16)
    (ds:S.natDegree=0) (dt:T.natDegree=0) (db:B.natDegree=0)
    (eq:E=N^32*(B*T)+S*(l*T^32+D^32)) (de:E.natDegree≤84)
    (i:ℕ) (lo:4 ≤ i) :
    S.coeff 0*(D.coeff i)^32=(N.coeff i)^32*(B.coeff 0*T.coeff 0):=by
  have h:=congrArg (fun p:F[X]=>p.coeff (i*32)) eq
  rw[coeff_eq_zero_of_natDegree_lt (by omega:E.natDegree < i*32),coeff_add,
      eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero dt,eq_C_of_natDegree_eq_zero ds,
      ←map_mul,coeff_mul_C,cPow78,coeff_C_mul,coeff_add,←map_pow (C:F→+*F[X]) (T.coeff 0) 32,coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree < i*32),zero_mul,zero_add,cPow78] at h
  exact (CharTwo.add_eq_zero.mp h.symm).symm

private theorem flatStop78 (η:BF64 →+* F) (ds:S.natDegree=0) (dt:T.natDegree=0)
    (db:B.natDegree=0) (sn:S≠0) (tn:T≠0) (bn:B≠0)
    (ln:(linear η low3).coeff 1≠0)
    (nc0:N.coeff 4=η c0) (nc1:N.coeff 8=η c1) (nc2:N.coeff 16=η c2)
    (eq:E=N^32*(B*T)+S*(linear η low3*T^32+D^32)) (de:E.natDegree≤84)
    (ke:K=D+linear η A73.rowY*T)
    (tc:∀ i:ℕ,i<32 → (beam (B*K) S 1).coeff i*(line (linear η low3) S).coeff 1=
        (beam (B*K) S 1).coeff 1*(line (linear η low3) S).coeff i) : False:=by
  let l:=linear η low3
  let y:=linear η A73.rowY
  let φ:BF64 →+* F:=(iterateFrobenius F 2 5).comp η
  have cf (z:BF64):φ z=(η z)^32:=by
    dsimp only[φ,RingHom.comp_apply]
    rw[iterateFrobenius_def]
    <;>rfl
  let t:=(l.coeff 1)^32*(T.coeff 0)^32*S.coeff 0
  let u:=(K.coeff 1)^32*S.coeff 0
  let v:=(l.coeff 1)^32*(B.coeff 0*T.coeff 0)
  have row (i:ℕ) (lo:4 ≤ i) (hi:i<32) (a b c:BF64)
      (ha:y.coeff i=η a) (hb:l.coeff i=η b) (hc:N.coeff i=η c) :
      t*φ a+u*φ b+v*φ c=0:=by
    have hh:=flatRow78 (add_linear η low3) sn bn ds db tc i (by omega) hi
    change l.coeff 1*K.coeff i=l.coeff i*K.coeff 1 at hh
    have kc:K.coeff i=D.coeff i+y.coeff i*T.coeff 0:=by
      rw[ke,coeff_add,eq_C_of_natDegree_eq_zero dt,coeff_mul_C,coeff_C_zero]
    rw[kc,ha,hb] at hh
    have ht:=congrArg (fun x:F=>x^32) hh
    rw[show (32:ℕ)=2^5 by decide,mul_pow,mul_pow,add_pow_char_pow _ _ 2,mul_pow] at ht
    have hs:=flatCoeff78 (A73.unt η).dl ds dt db eq de i lo
    rw[hc] at hs
    dsimp only[t,u,v]
    rw[cf,cf,cf]
    linear_combination (S.coeff 0)*ht- (l.coeff 1)^32*hs+
      ((K.coeff 1)^32*S.coeff 0*(η b)^32)*
       CharTwo.two_eq_zero (R:=F)
  have sz:S.coeff 0≠0:=by intro h;apply sn;exact (eq_C_of_natDegree_eq_zero ds).trans (by rw[h,map_zero])
  have tz:T.coeff 0≠0:=by intro h;apply tn;exact (eq_C_of_natDegree_eq_zero dt).trans (by rw[h,map_zero])
  apply detFlat78 φ (t:=t) (u:=u) (v:=v) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ln) (pow_ne_zero _ tz)) sz)
  ·exact row 4 (by decide) (by decide) a0 b0 c0
     (uek η A73.rowY 2) (uek η low3 2) nc0
  ·exact row 8 (by decide) (by decide) a1 b1 c1
     (uek η A73.rowY 3) (uek η low3 3) nc1
  ·exact row 16 (by decide) (by decide) a2 b2 c2
     (uek η A73.rowY 4) (uek η low3 4) nc2
end
section
set_option maxHeartbeats 5800000
open ucw
private def rowM78:List BF64:=[elt 1462363865569063631, elt 13441323501902239633,
  elt 2322049297448366215, elt 7356811269969866638, elt 495541006127658561]
private def rowN78:List BF64:=[elt 14507540657468855355, elt 9605351795903344506,
  elt 12650599774402462991, elt 6999958194050891920, elt 11585076597524068211, elt 5720810528518376241, 1]

private theorem splitH78 (η:BF64 →+* F) :
    linear η A73.rowH=linear η rowM78+(linear η rowN78)^32:=by
  have eq:A73.rowH=plus rowM78 (ucw.shift 5 rowN78):=by decide +kernel
  unfold linear
  rw[eq,lplus,lshift]
  rfl

variable {A V z P T l D R X₀ p e B H y:F[X]}

private theorem tPower78 (add:AddPoly l) (l1:l.coeff 1≠0) (an:A≠0) (zn:z≠0)
    (nz:(A*P).derivative≠0) (av:V^32=A*z) (et:l*T^32+D^32=P*z) :
    T≠0 ∧ 32*T.natDegree+A.natDegree=(A*P).derivative.natDegree+z.natDegree := by
  have zero:(A*z).derivative=0:=by rw[←av,A73.u0E]
  rw[derivative_mul] at zero
  have h:A*(C (l.coeff 1)*T^32)=(A*P).derivative*z:=by
    rw[←splitDiff78 add et,derivative_mul,derivative_mul]
    linear_combination P*zero - (P*A.derivative*z)*CharTwo.two_eq_zero (R:=F[X])
  have tn:T≠0:=by
    intro hz
    rw[hz,zero_pow (by decide : (32:ℕ)≠0),mul_zero,mul_zero] at h
    exact mul_ne_zero nz zn h.symm
  refine ⟨tn,?_⟩
  have d:=congrArg natDegree h
  rw[natDegree_mul nz zn,natDegree_mul an (mul_ne_zero (C_ne_zero.mpr l1) (pow_ne_zero _ tn)),
     natDegree_mul (C_ne_zero.mpr l1) (pow_ne_zero _ tn),natDegree_pow,natDegree_C] at d
  omega

private theorem xPower78 (av:V^32=A*z) (et:l*T^32+D^32=e*B*z)
    (jb:((y+H^32)*e+p)*B=(l*e^32+p^32)*A)
    (rr:R=e*V+H*T) (xx:X₀=p*V+H*D):
    l*R^32+X₀^32=(p+y*e)*B*z:=by
  calc
    _=(l*e^32+p^32)*V^32+H^32*(l*T^32+D^32):=by
      rw[rr,xx,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
      simp only[mul_pow]
      ring
    _=_:=by
      rw[av,et,←mul_assoc,←jb]
      linear_combination (H^32*e*B*z)*CharTwo.two_eq_zero (R:=F[X])

private theorem maxPower78 (dl:l.natDegree=16):
    32*D.natDegree≤(l*T^32+D^32).natDegree ∧
    (T≠0 → 32*T.natDegree+16≤(l*T^32+D^32).natDegree):=by
  by_cases tn:T=0
  ·rw[tn,zero_pow (by decide : (32:ℕ)≠0),mul_zero,zero_add,natDegree_pow]
   simp
  have ln:l≠0:=by intro hz;rw[hz,natDegree_zero] at dl;omega
  have le:(l*T^32).natDegree=16+32*T.natDegree:=by
    rw[natDegree_mul ln (pow_ne_zero _ tn),dl,natDegree_pow]
  rw[A73.dom67 (by rw[le,natDegree_pow];omega),le,natDegree_pow]
  omega

private theorem dPower78 (dl:l.natDegree=16) (dy:y.natDegree=16)
    (et:l*T^32+D^32=e*B*z) (ex:l*R^32+X₀^32=(p+y*e)*B*z) :
    32*D.natDegree≤e.natDegree+B.natDegree+z.natDegree ∧
    32*R.natDegree+16≤B.natDegree+z.natDegree+max (e.natDegree+16) p.natDegree ∧
    32*X₀.natDegree≤B.natDegree+z.natDegree+max (e.natDegree+16) p.natDegree := by
  have t:=maxPower78 (D:=D) (T:=T) dl
  have x:=maxPower78 (D:=X₀) (T:=R) dl
  rw[et] at t
  rw[ex] at x
  have a:=natDegree_mul_le (p:=e*B) (q:=z)
  have b:=natDegree_mul_le (p:=e) (q:=B)
  have c:=natDegree_mul_le (p:=(p+y*e)*B) (q:=z)
  have d:=natDegree_mul_le (p:=p+y*e) (q:=B)
  have u:=natDegree_add_le p (y*e)
  have v:=natDegree_mul_le (p:=y) (q:=e)
  by_cases hn:R=0
  ·rw[hn,natDegree_zero];omega
  have :=x.2 hn
  omega
end
section
set_option maxHeartbeats 5700000
open ucw
variable {B S T D N Ydeg78 E K l z R X₀ M J e p H y G U:F[X]}

private theorem sep78 (add:AddPoly l) (l1:l.coeff 1≠0)
    (gg:U=G*B) (eq:U=l*e^32+p^32) (be:IsCoprime B e) : B.Separable:=by
  have cp:IsCoprime B (C (l.coeff 1)):=by
    refine ⟨0,C ((l.coeff 1)⁻¹),?_⟩
    rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ l1,map_one]
  have h:=splitDiff78 (P:=U) (z:=1) (T:=e) (D:=p) add (by rw[mul_one,eq])
  rw[mul_one] at h
  have u:IsCoprime B U.derivative:=by rw[h];exact cp.mul_right be.pow_right
  rw[gg,derivative_mul] at u
  rw[separable_def]
  exact u.of_mul_add_right_right.of_mul_right_right

private theorem crossSmall78 (jx:J=(y+H^32)*e+p)
    (rr:R=e*(z*S)+H*T) (xx:X₀=p*(z*S)+H*D)
    (ke:K=D+y*T) (sn:S≠0) (zn:z≠0) (tn:T≠0)
    (vw:85≤(z*S).natDegree) (te:T.natDegree≤108) (de:D.natDegree≤108)
    (re:R.natDegree≤110) (xe:X₀.natDegree≤110)
    (ed:e.natDegree≤2030) (wn:(J*e).derivative≠0)
    (wd:2640≤(J*e).derivative.natDegree) : (K*T).derivative≠0:=by
  let a:=p*T+e*D
  have eq:z*S*a=X₀*T+R*D:=by
    dsimp only[a]
    rw[xx,rr]
    linear_combination -(H*D*T)*CharTwo.two_eq_zero (R:=F[X])
  have dd:a.natDegree≤135:=by
    by_cases h:a=0
    ·rw[h,natDegree_zero];omega
    have hh:=natDegree_add_le (X₀*T) (R*D)
    rw[←eq,natDegree_mul (mul_ne_zero zn sn) h] at hh
    have k:=natDegree_mul_le (p:=X₀) (q:=T)
    have m:=natDegree_mul_le (p:=R) (q:=D)
    omega
  apply ratioDiff78 (H:=H) (d:=a) _ tn wn (by omega)
  dsimp only[a]
  rw[jx,ke]
  linear_combination -(e*D)*CharTwo.two_eq_zero (R:=F[X])

private theorem smallTables78 (dy:y.natDegree=16) (dm:M.natDegree=16)
    (bt:B.natDegree≤1370) (te:T.natDegree≤108) (de:D.natDegree≤108)
    (re:R.natDegree≤110) (xe:X₀.natDegree≤110) :
    (B*(R+M*T)).natDegree≤B.natDegree+max R.natDegree (16+T.natDegree) ∧
    (B*(X₀+M*D+y*(R+M*T))).natDegree≤1510:=by
  have r0:=(natDegree_add_le R (M*T))
  have r1:=natDegree_mul_le (p:=M) (q:=T)
  have c0:=natDegree_mul_le (p:=M) (q:=D)
  have c1:=natDegree_mul_le (p:=y) (q:=R+M*T)
  have c2:=natDegree_add_le X₀ (M*D)
  have c3:=natDegree_add_le (X₀+M*D) (y*(R+M*T))
  constructor <;> apply natDegree_mul_le.trans <;> omega

private theorem finishFlat78 [PerfectRing F 2] (η:BF64 →+* F)
    (leq:l=linear η low3) (yeq:y=linear η A73.rowY)
    (heq:H=linear η A73.rowH)
    (al:AddPoly l) (l1:l.coeff 1≠0)
    (jx:J=(y+H^32)*e+p) (et:l*T^32+D^32=e*B*z) (ex:l*R^32+X₀^32=(p+y*e)*B*z)
    (rr:R=e*(z*S)+H*T) (xx:X₀=p*(z*S)+H*D)
    (sn:S≠0) (zn:z≠0) (tn:T≠0) (bn:B≠0)
    (cop:IsCoprime B e) (bs:IsCoprime B S) (bz:IsCoprime B z) (sep:B.Separable)
    (vw:85≤(z*S).natDegree) (ds:S.natDegree≤132)
    (bt:B.natDegree≤1370) (te:T.natDegree≤108) (de:D.natDegree≤108)
    (re:R.natDegree≤110) (xe:X₀.natDegree≤110)
    (re0:B.natDegree=0 → R.natDegree≤84)
    (ed:e.natDegree≤2030) (wn:(J*e).derivative≠0)
    (wd:2640≤(J*e).derivative.natDegree) : False:=by
  let M:=linear η rowM78
  let N:=linear η rowN78
  let K:=D+y*T
  let E:=B*(R+M*T)
  have dm:M.natDegree=16:=udv η rowM78 4 (by decide) (by decide +kernel)
  have dn:N.natDegree=64:=udv η rowN78 6 (by decide) (by decide +kernel)
  have dl:l.natDegree=16:=leq.symm ▸ (A73.unt η).dl
  have dy:y.natDegree=16:=yeq.symm ▸ (A73.unt η).dy
  have ay:AddPoly y:=by rw[yeq];exact add_linear _ _
  have det:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8:=by
    rw[yeq,leq,show (8:ℕ)=2^3 by decide,show (16:ℕ)=2^4 by decide,uek,uek,uek,uek]
    exact detShort78 η
  have kw:=crossSmall78 jx rr xx (show K=D+y*T from rfl) sn zn tn vw te de re xe ed wn wd
  have h:H=M+N^32:=heq.trans (splitH78 η)
  have ee:E=N^32*(B*T)+S*(l*T^32+D^32):=by
    dsimp only[E]
    rw[et,rr,h]
    linear_combination (B*M*T)*CharTwo.two_eq_zero (R:=F[X])
  obtain ⟨e0,e1⟩:=smallTables78 dy dm bt te de re xe
  have det0:E.natDegree≤B.natDegree+max R.natDegree (16+T.natDegree):=e0
  have low:E.natDegree≤1510:=by omega
  rw[h] at rr xx
  obtain ⟨tc,tq⟩:=pairLift78 (P:=B*K) (E:=B*(X₀+M*D+y*(R+M*T))) al et ex rr xx rfl rfl (by rw[dn];omega) (by rw[dn];omega)
  have zero:=forceFlat78 sep bs al ay l1 dl dy dn det sn tn bn rfl kw de ee low tc tq
  have db:=forceConst78 cop bs bz sep zero (splitDiff78 al et)
  have rs0:=re0 db
  obtain ⟨ds0,dt0,_⟩:=forceDegrees78 al l1 dl dy dn sn tn bn (show K=D+y*T from rfl)
      ds db (by omega) ee te tq zero
  rw[leq] at l1 ee tq
  exact flatStop78 (N:=N) η ds0 dt0 db sn tn bn l1 (uek η rowN78 2) (uek η rowN78 3)
    (uek η rowN78 4) ee (by omega) (by dsimp only[K];rw[yeq]) tq
end
section
open ucw
set_option maxHeartbeats 7200000
private theorem full78 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
    (heq:h=linear η high3) (leq:l=linear η low3)
 (l1:l.coeff 1≠0) (jj:S.J=G*A) (gg:S.U=G*B)
 (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0) (wn:(S.J*S.e).derivative≠0)
 (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (lo:65351≤S.U.natDegree+S.e.natDegree) (hi:S.U.natDegree+S.e.natDegree≤66679)
 (ch:30*A.natDegree ≤31*(S.J*S.e).derivative.natDegree)
 (wd:(S.J*S.e).derivative.natDegree ≤ S.e.natDegree+max S.e.natDegree p.natDegree) :
 ∀ i:ℕ,i<32 → (beam S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=cross76 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=res76 jj gg uu f.low gn
 have l0:=lin_zero f.low
 have tc (i:ℕ) (hi:i<32) :
   (beam A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (beam A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[←mul_assoc,←mul_assoc,←rs i hi,←rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have tz:(A*(S.e*B)).derivative=0:=by
  by_contra nz
  have c:=charge l A (A*(S.e*B)) an nz (dvd_mul_right _ _) l0 l1 (by
   intro i lt
   have t:=tc i (by omega)
   rw[line_one _ _ l0,beam_one,mul_one] at t
   rw[←t,mul_comm _ (C _ * A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=rs 1 (by decide)
  rw[beam_one,beam_one,mul_one,line_one _ _ l0] at d
  have sd:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul gn nz] at sd
  have le:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
  have dn:(S.e^33*(C (l.coeff 1)*A)).natDegree=33*S.e.natDegree+A.natDegree:=by
   rw[natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn an),natDegree_pow,
      natDegree_mul cn an,natDegree_C,zero_add]
  have hd:(A*(S.e*B)).derivative.natDegree+G.natDegree=33*S.e.natDegree+A.natDegree:=by
   have sl:((S.J*S.e).derivative*B).natDegree<(S.e^33*(C (l.coeff 1)*A)).natDegree:=by omega
   have he:=natDegree_sub_eq_right_of_natDegree_lt sl
   rw[d,natDegree_mul gn nz,dn] at he
   omega
  have j:A.natDegree+G.natDegree=65536+S.e.natDegree:=by omega
  have u:B.natDegree+G.natDegree=S.U.natDegree:=by omega
  have w:32*(S.J*S.e).derivative.natDegree≤32*S.e.natDegree+S.U.natDegree:=by omega
  obtain ⟨_,ed,_,_,_,_,bd,wl⟩:=DegF78.range j u lo hi top w ch c hd
  have ac:IsCoprime A (S.e*B):=
    (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
  have cop:IsCoprime B S.e :=
    (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      (by rw[f.len]; exact dvd_pow_self _ (by decide))
  have rev:beam (S.e*B) A 1= -(beam A (S.e*B) 1):=by unfold beam;ring
  obtain ⟨a,b,raw⟩:=stillSplit78 (P:=S.e*B) f.low l1 an (by
    intro i lt
    rw[rev,coeff_neg,coeff_neg]
    linear_combination -(tc i lt))
  obtain ⟨z,s,T,D,zn,sn,dd,vv,et,_⟩:=reduce78 f.low l1 an ac a b raw
  obtain ⟨tn,tt⟩:=tPower78 f.low l1 an zn nz vv et
  have va:=congrArg natDegree vv
  rw[natDegree_pow,natDegree_mul an zn] at va
  have vs:s.natDegree+z.natDegree=(z*s).natDegree:=by rw[natDegree_mul zn sn,Nat.add_comm]
  have zz:31*z.natDegree≤A.natDegree:=by omega
  let H:=linear η A73.rowH
  let y:=linear η A73.rowY
  let X₀:=p*(z*s)+H*D
  let R:=S.e*(z*s)+H*T
  have jx:S.J=(y+H^32)*S.e+p:=by rw[f.ej,heq,A73.high67]
  have jb:((y+H^32)*S.e+p)*B=(l*S.e^32+p^32)*A:=by rw[←jx,←uu,jj,gg];ring
  have ex:=xPower78 vv et jb (show R=_ from rfl) (show X₀=_ from rfl)
  obtain ⟨ff,rr,xx⟩:=dPower78 (by rw[leq];exact (A73.unt η).dl) (A73.unt η).dy et ex
  obtain ⟨zcut,vw,_,ds,de,te,re,xe⟩:=DegF78.roots j u lo hi top w ch c hd zz va vs tt ff rr xx
  have bs:=ab.symm.of_isCoprime_of_dvd_right dd
  exact finishFlat78 η leq rfl rfl f.low l1 jx et ex rfl rfl sn zn tn bn cop
    bs.of_mul_right_right bs.of_mul_right_left (sep78 f.low l1 gg uu cop)
    vw ds bd te de re xe (by intro db;omega) ed wn wl
 intro i lt
 have t:=tc i lt
 rw[beam_one,tz,zero_mul,zero_mul,line_one _ _ l0] at t
 have eq:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr l1) an)
 have d:=rs i lt
 rw[eq,mul_zero] at d
 exact sub_eq_zero.mp d

private theorem impossible78 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
    (heq:h=linear η high3) (leq:l=linear η low3)
    (l1:l.coeff 1≠0) (dl:l.natDegree=16)
    (jj:S.J=G*A) (gg:S.U=G*B) (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0)
    (wn:(S.J*S.e).derivative≠0)
    (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (lo:65351≤S.U.natDegree+S.e.natDegree) (hi:S.U.natDegree+S.e.natDegree≤66679)
    (ch:30*A.natDegree ≤31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree ≤ S.e.natDegree+max S.e.natDegree p.natDegree) : False := by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have ex:=full78 η f heq leq l1 jj gg ab gn an bn wn cost lo hi ch wd
 have ex1:=ex 1 (by decide)
 rw[beam_one,line_one _ _ (lin_zero f.low)] at ex1
 have cop:IsCoprime B S.e :=
  (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len]; exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply ab.symm.dvd_of_dvd_mul_right
  apply (show IsCoprime B (S.e^33) from cop.pow_right).dvd_of_dvd_mul_left
  rw[←ex1]
  exact dvd_mul_left _ _
 have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
 have db:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv cn
  rw[natDegree_C] at g
  omega
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 have rel (i:ℕ) (hi:i<32) := residue75 jj gg uu f.low gn i hi (ex i hi)
 have sa:=still75_of_rel ac (fun i _ hi=>rel i hi)
 have st:=still75_of_rel ac.symm (fun i _ hi=>(rel i hi).symm)
 have ma:=sa.mod32
 have mt:=st.mod32
 rw[natDegree_mul f.en bn] at mt
 have sep:=congrArg natDegree ex1
 rw[natDegree_mul wn bn,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn an),natDegree_pow,natDegree_mul cn an,natDegree_C,db] at sep
 have j:A.natDegree+S.U.natDegree=65536+S.e.natDegree:=by omega
 have w:32*(S.J*S.e).derivative.natDegree≤32*S.e.natDegree+S.U.natDegree:=by omega
 have eqw:(S.J*S.e).derivative.natDegree=33*S.e.natDegree+A.natDegree:=by omega
 have ta:S.e.natDegree%32=0:=by omega
 obtain ⟨ey,lt,ne⟩:=DegF78.zeroStart j lo hi top w eqw ta ma
 by_cases z:A.natDegree+S.e.natDegree=0
 ·have jb:(h*S.e+p)*B=(l*S.e^32+p^32)*A:=by rw[←f.ej,←uu,jj,gg];ring
  rw[heq,leq] at jb
  exact haltConst78 η db bn (by omega) f.en (by omega) (by omega) jb
 let H:=linear η A73.rowH
 let y:=linear η A73.rowY
 have hh:h=y+H^32:=heq.trans (A73.high67 η)
 have dy:y.natDegree=16:=(A73.unt η).dy
 have r:=((stillpow75 H).mul st).add ((stillpow75 p).mul sa)
 have md:=r.mod32
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,gg];ring
  rw[f.ej,hh,uu,add_mul,add_mul _ _ A] at t
  exact t
 have de:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je + (p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) an),natDegree_mul (pow_ne_zero _ f.en) an,
   natDegree_pow,dl];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en bn),natDegree_mul f.en bn,db,dy];omega
 have d0:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.dom67 (by omega),lp,yp];omega
 have d1:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn bn,db,add_zero]
 have d2:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[de,A73.dom67 (by omega),d1,d0]
 rw[d2] at md
 obtain ⟨dp,ea,tt⟩:=DegF78.zeroEnd j lo hi top w eqw ta ma md
 exact haltLinear78 f.low (add_linear η A73.rowY) (add_linear η A73.rowH) dl dy
   (by omega) (by omega) db bn f.en dp sa st de

private theorem cut78 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (heq:h=linear η high3) (leq:l=linear η low3)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (dl:l.natDegree=16) (hs:∃y H:F[X], h=y+H^32 ∧ y.natDegree=16 ∧ H.derivative.natDegree=0)
    (hi:S.U.natDegree+S.e.natDegree≤66679) : Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 by_cases small:S.U.natDegree+S.e.natDegree≤65350
 ·exact uBkn f wn l1 dl hs small
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=uDdY S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine ⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra hp
  have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have ch:=common S.J S.e S.U h l p G A B jj gg uu f.low f.ej f.high gn an ab wn l1 cost
  have wd:=uApm S.J S.e 1 h p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  exact impossible78 η f heq leq l1 dl jj gg ab gn an bn wn cost (by omega) hi ch wd
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]

end
private theorem gapJet9 {K:Type} [Field K] (ι:F →+* K) (x:K)
 {A U l:F[X]} (an:A≠0) (cop:IsCoprime A U)
 (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
 (tc:∀i:ℕ,i<32→ (beam A U 1).coeff i*(line l A).coeff 1=
    (beam A U 1).coeff 1*(line l A).coeff i) :
 (A.map ι).rootMultiplicity x=0 ∨ 31≤(A.map ι).rootMultiplicity x:=by
 let d:=(A.map ι).rootMultiplicity x
 by_cases dz:d=0
 ·exact Or.inl dz
 right
 change 31≤d
 by_contra! sm
 have ax:(A.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mp (Nat.pos_of_ne_zero dz)
 have ux:(U.map ι).eval x≠0:=by
  intro z
  obtain ⟨r,s,h⟩:=cop.map (Polynomial.mapRingHom ι)
  have eq:=congrArg (eval x) h
  change (r*A.map ι+s*U.map ι).eval x=(1:K[X]).eval x at eq
  simp only[eval_add,eval_mul,ax,z,mul_zero,add_zero,eval_one] at eq
  exact zero_ne_one eq
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro z;rw[z,coeff_zero] at c1;contradiction
 have ld:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (A.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) an ((taylor_eq_zero _ _).mp e)
 have td:(taylor x (A.map ι)).natTrailingDegree=d:=by
  rw[taylor_apply];exact (rootMultiplicity_eq_natTrailingDegree).symm
 have vanish:(((line l A).coeff d).map ι).eval x=0:=by
  rw[line_eval]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rw[natTrailingDegree_mul ln tn,ld,td];omega
 have jetd:(((jet A).coeff d).map ι).eval x≠0:=by
  rw[jet_coeff,←hasseDeriv_map,←taylor_coeff,←td]
  exact coeff_natTrailingDegree_ne_zero.mpr tn
 have beamd:(((beam A U 1).coeff d).map ι).eval x≠0:=by
  have one:jet (1:F[X])=1:=by simp[jet]
  rw[beam,one,mul_one,coeff_sub,coeff_C_mul,coeff_C_mul,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_mul,eval_sub,eval_mul,eval_mul,ax,zero_mul,sub_zero]
  exact mul_ne_zero ux jetd
 have det:(beam A U 1).coeff d*(line l A).coeff (1+d)=
       (beam A U 1).coeff (1+d)*(line l A).coeff d:=by
  apply mul_right_cancel₀ (show (line l A).coeff 1≠0 by rw[line_one _ _ l0];exact mul_ne_zero (C_ne_zero.mpr l1) an)
  rw[mul_right_comm,tc _ (by omega),mul_right_comm ((beam A U 1).coeff (1+d)) ((line l A).coeff d),tc (1+d) (by omega)]
  ring
 have ev:=congrArg (fun p:F[X]=>(p.map ι).eval x) det
 simp only[Polynomial.map_mul,eval_mul,vanish,mul_zero] at ev
 exact mul_ne_zero beamd (line_ne ι x l A an l0 l1) ev
private theorem jetExtra9 {K:Type} [Field K] [CharP K 2] (ι:F →+* K) (x:K)
 {A B J E l:F[X]} (bn:B≠0) (ax:(A.map ι).eval x≠0)
 (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
 (tc:(beam J E B).coeff 2*(line l A).coeff 1=(beam J E B).coeff 1*(line l A).coeff 2)
 (bx:(B.map ι).rootMultiplicity x=1)
 (wn:((J*E).derivative.map ι)≠0):
 2≤((J*E).derivative.map ι).rootMultiplicity x:=by
 have b0:(B.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero bn)).mp (by omega)
 have b1:(B.map ι).derivative.eval x≠0:=by
  intro z
  have m:=(one_lt_rootMultiplicity_iff_isRoot (Polynomial.map_ne_zero bn)).mpr ⟨b0,z⟩
  omega
 let v:=C E*jet J-C J*jet E
 have v0:v.coeff 0=0:=by rw[show v=C E*jet J-C J*jet E from rfl,coeff_sub,coeff_C_mul,coeff_C_mul,jet_zero,jet_zero,mul_comm,sub_self]
 have v1:v.coeff 1=(J*E).derivative:=by
  have one:jet (1:F[X])=1:=by simp[jet]
  have q:=beam_one J E 1
  rw[beam,one,mul_one,mul_one] at q
  exact q
 have cq:(beam J E B).coeff 2=v.coeff 2*B+(J*E).derivative*B.derivative:=by
  have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
  change (v*jet B).coeff 2=_
  rw[coeff_mul,h]
  simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,v0,zero_mul,zero_add,
   jet_zero,jet_coeff _ 1,hasseDeriv_one,v1]
  ring
 rw[cq,beam_one,line_one _ _ l0] at tc
 have ev:=congrArg (fun p:F[X]=>(p.map ι).eval x) tc
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_add,eval_C,
  b0,mul_zero,zero_add,zero_mul,←derivative_map] at ev
 have cn:ι (l.coeff 1)≠0:=(map_ne_zero_iff ι ι.injective).mpr l1
 have wx:= (mul_eq_zero.mp ((mul_eq_zero.mp ev).resolve_right (mul_ne_zero cn ax))).resolve_right b1
 apply (one_lt_rootMultiplicity_iff_isRoot wn).mpr
 rw[←Polynomial.map_mul,derivative_map] at wx
 refine ⟨wx,?_⟩
 rw[←derivative_map]
 have dv:((J*E).map ι).derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  ·have h:((n+1+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
  ·have h:((n+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
 rw[dv];exact eval_zero

private theorem gapSite9 {K:Type} [Field K] [CharP K 2] (ι:F →+* K)
 {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
 (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0) :
 (∀x:K,(S.U.map ι).rootMultiplicity x≤1 →
   ((S.J.map ι).rootMultiplicity x≤1 ∨ 31≤(S.J.map ι).rootMultiplicity x) ∧
   ((S.J.map ι).rootMultiplicity x=0 → (S.U.map ι).rootMultiplicity x=1 →
     2≤((S.J*S.e).derivative.map ι).rootMultiplicity x)) ∨
 Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=uDdY S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 by_cases sm:G.natDegree≤(2097152+33*S.U.natDegree+96*S.e.natDegree)/96
 ·right
  refine ⟨1,by decide,G,gn,by omega,?_⟩
  intro R _ _ σ x y nil hj hu _
  rw[pow_one] at nil
  rw[nil,add_zero,bez,map_add,map_mul,map_mul]
  change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
  rw[hj,hu,zero_mul,zero_mul,add_zero]
 left
 have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=cross76 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=res76 jj gg uu f.low gn
 have l0:=lin_zero f.low
 have tc (i:ℕ) (hi:i<32) :
   (beam A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (beam A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[←mul_assoc,←mul_assoc,←rs i hi,←rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 intro x hi
 have ga:=gapJet9 ι x an ac l0 l1 tc
 have nu:=congrArg (fun p:F[X] => (p.map ι).rootMultiplicity x) gg
 have nj:=congrArg (fun p:F[X] => (p.map ι).rootMultiplicity x) jj
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero bn))] at nu
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero an))] at nj
 refine ⟨by omega,?_⟩
 intro j0 u1
 have ax:(A.map ι).eval x≠0:=by
  intro z
  have := (rootMultiplicity_pos (Polynomial.map_ne_zero an)).mpr (show (A.map ι).IsRoot x from z)
  omega
 exact jetExtra9 ι x bn ax l0 l1 (cr 2 (by decide)) (by omega) (Polynomial.map_ne_zero wn)

end uAny
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uC8q (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
   S.J=J ∧ S.e=e ∧ S.U=C (A.gamma^4)*U ∧
   S.U.natDegree=U.natDegree∧B.den.natDegree=2^j*S.e.natDegree ∧
   ∀ M:ℕ,Witness S M → Mass (A.secondG B) U sites≤(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=uic (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
 have vd:V.natDegree=U.natDegree:=natDegree_C_mul gn
 have de:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 have jd:J.natDegree=e.natDegree+D0:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have red:IsCoprime J e:=by
  have rr:=A.u8l B
  rw[gd,ed] at rr
  exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp rr
 have loc:V=Ndom*e^(2^(j+2))+J^(2^(j+2)):=by
  have loc:Ndom*B.den ^ 4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at loc
  unfold V g
  rw[map_pow]
  linear_combination -loc-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have redU:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=red.pow
  obtain ⟨u,v,eq⟩:=r
  refine ⟨u,v-u*Ndom,?_⟩
  rw[loc]
  linear_combination eq
 have ej:J=linear emb hi*e+a:=by
  unfold a
  linear_combination -(linear emb hi*e)*CharTwo.two_eq_zero (R:=K[X])
 have eu:V=linear emb lo*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[loc,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have du:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have dx:=A.u0d B j J e gd ed (linear emb lo) (linear emb hi) ld split
  rw[vd]
  change (alphaY (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a :=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 refine ⟨S,a,frame,rfl,rfl,rfl,vd,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm sites
theorem uCRR (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (wn:(J*e).derivative≠0) (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (8*66680≤8*U.natDegree+B.den.natDegree ∧
   ∀x:L, ((J.map (algebraMap K L)).rootMultiplicity x≤1 ∨ 31≤(J.map (algebraMap K L)).rootMultiplicity x) ∧
    ((J.map (algebraMap K L)).rootMultiplicity x=0 → (U.map (algebraMap K L)).rootMultiplicity x=1 →
     2≤((J*e).derivative.map (algebraMap K L)).rootMultiplicity x)) ∨
  96*Mass (A.secondG B) U sites ≤ 2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,sj,se,su,dy,dz,bound⟩:=uC8q A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have l1:(linear emb low3).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide +kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 by_cases d:8*66680≤8*U.natDegree+B.den.natDegree
 ·rcases uAny.gapSite9 (algebraMap K L) f dn l1 with gap|cut
  ·left
   refine ⟨d,fun x=>?_⟩
   specialize gap x
   have gn:C ((algebraMap K L) (A.gamma^4))≠0:=C_ne_zero.mpr
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (pow_ne_zero _ A.gamma_ne))
   have ys:U.Separable:=uic (c:=C A.eta) B.coprime
   rw[sj,se,su,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero gn
     (Polynomial.map_ne_zero ys.ne_zero)),rootMultiplicity_C,zero_add] at gap
   exact gap (rootMultiplicity_le_one_of_separable (ys.map (f:=algebraMap K L)) x)
  right
  have le:=bound _ (f.witness cut)
  omega
 right
 have cut:=uAny.cut78 emb f rfl rfl dn l1 (A73.unt emb).dl ⟨_,_,A73.high67 emb,(A73.unt emb).dy,by rw[A73.u0G,natDegree_C]⟩ (by omega)
 have le:=bound _ (f.witness cut)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
