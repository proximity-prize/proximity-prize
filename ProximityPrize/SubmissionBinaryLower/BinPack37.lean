import ProximityPrize.SubmissionBinaryLower.BinPack35
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def uvw : List BF64 := [elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681]
def uth : List BF64 := [elt 955542819736927190, elt 4208519503648908298, elt 13021120317473202487, elt 9281985181368909573, elt 12352434683252023807, elt 7747691223880749925, elt 16575778242268773647, elt 18064842067500897013, elt 14562687645878116690, elt 9703962476141050970, elt 854866226662789113, elt 3242185458614496027, elt 8483308108332748046, elt 16496163080682504988, elt 7171768176953493829, elt 6853309722230355048, elt 758289552086356379, elt 1]
private theorem uDJJ:row21=plus uvw (shift 4 uth):=by decide +kernel
theorem uBOG:Ndom=linear emb uvw+(linear emb uth)^(2^4):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJJ,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end

section
set_option maxHeartbeats 5500000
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
def uAYe (heightU denZ m:ℤ) : Prop :=
 4*denZ+8≤heightU ∧
 (116480≤heightU ∨
  (14*heightU≤68*denZ ∧ 2097152≤18*heightU+4*denZ) ∨
  (59*heightU≤4194400+52*denZ ∧ 48*m≤2097152+8*denZ+17*heightU) ∨
  (heightU≤116480 ∧ 240*m≤2097152+130*heightU+12*denZ))

theorem uCRO (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  uAYe U.natDegree B.den.natDegree (Mass (A.secondG B) U sites):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 2 J e jn en gd ed num sites uvw uth 131072
  (by decide) (udv emb uvw 3 (by decide) (by decide +kernel)) uBOG
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold uAYe
 let v:=S.U.natDegree-16*S.e.natDegree
 constructor
 ·omega
 by_cases big:116480≤S.U.natDegree
 ·left;omega
 right
 by_cases lo:2097152≤18*S.U.natDegree+4*B.den.natDegree ∧ 14*S.U.natDegree≤68*B.den.natDegree
 ·left;omega
 right
 have hd:(linear emb uth).natDegree=131072:=
   udv emb uth 17 (by decide) (by decide +kernel)
 have hn:(linear emb uth)≠0:=by intro hz;rw[hz,natDegree_zero] at hd;omega
 let d:=S.e.natDegree
 let c:=S.U.natDegree/16
 let k:=c+2*d
 let u:=2*c+d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree≤c:=by unfold c d;omega
 have pk:d+u≤c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 have cut:Cut S M:=by
  by_cases uu:u<v
  ·have ku:k<v:=by unfold u c at uu;unfold k c;omega
   have hu:v+u<131072:=by unfold u c;omega
   exact f.uDy9 (d:=d) rfl hv hd hn cc 1 u k 3 M (by decide) (by decide)
    pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
  exact f.asym70 hd c u k M cc (by unfold u c;omega)
   (by unfold u c at uu ⊢;omega) pk (by unfold u k c;omega) (by decide)
   (by unfold M;omega) (by unfold k u;omega)
 let y:=S.U.natDegree/16
 let k₁:=(4*y+12*d)/8
 by_cases stop:S.U.natDegree≤M+k₁
 ·have pay:=bound _ (f.witness cut)
  unfold M k c at pay stop
  unfold k₁ y at stop
  unfold d at pay stop
  left; omega
 have few:max S.e.natDegree a.natDegree≤y:=by unfold y;omega
 let M₁:=(131072+k₁+11*S.U.natDegree)/16
 have w₁:Witness S M₁:=by
  apply f.u7a hd y (y+k₁-d) k₁ 11 16 M₁
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact uABo f sep (f.witness cut) (by omega : M+k₁<S.U.natDegree) db div
  ·exact few
  ·unfold M₁ k₁ y;omega
  ·decide
  ·decide
  ·unfold M₁;omega
  ·unfold k₁;omega
 let k₃:=(5*y+11*d)/6
 let M₃:=(131072+k₃+10*S.U.natDegree)/16
 have w₃:Witness S M₃:=by
  apply f.u7a hd y (y+k₃-d) k₃ 10 16 M₃
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact uABo f sep w₁ (by unfold M₁ k₁ k₃ y;omega : M₁+k₃<S.U.natDegree) db div
  ·exact few
  ·unfold M₃ k₃ y;omega
  ·decide
  ·decide
  ·unfold M₃;omega
  ·unfold k₃;omega
 let k₂:=(6*y+10*d)/4
 let M₂:=(131072+k₂+9*S.U.natDegree)/16
 have room:M₃+k₂<S.U.natDegree:=by
  unfold M₃ k₃ k₂ y
  omega
 have w₂:Witness S M₂:=by
  apply f.u7a hd y (y+k₂-d) k₂ 9 16 M₂
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact uABo f sep w₃ room db div
  ·exact few
  ·unfold M₂ k₂ y;omega
  ·decide
  ·decide
  ·unfold M₂;omega
  ·unfold k₂;omega
 let k₄:=2*y+3*d
 by_cases full:S.U.natDegree≤M₂+k₄
 ·left
  have pay:=bound _ w₂
  unfold M₂ k₂ y d at pay
  unfold M₂ k₄ k₂ y d at full
  omega
 right
 let M₄:=(131072+k₄+8*S.U.natDegree)/15
 have w₄:Witness S M₄:=by
  apply f.u7a hd y (y+k₄-d) k₄ 8 15 M₄
  ·unfold d;omega
  ·unfold y;omega
  ·intro b db div
   exact uABo f sep w₂ (by omega : M₂+k₄<S.U.natDegree) db div
  ·exact few
  ·unfold M₄ k₄ y;omega
  ·decide
  ·decide
  ·unfold M₄;omega
  ·unfold k₄;omega
 have pay:=bound _ w₄
 unfold M₄ k₄ y d at pay
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
section
set_option maxHeartbeats 1100000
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

theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    30*A.natDegree ≤ 31*(J*e).derivative.natDegree:=by
 have l0:=lin_zero add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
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
 have ex:=uDbI _ _ _ gn dv (top i 1) (top 1 i)
 unfold L R at ex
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

theorem uBkn {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (hi:991*S.U.natDegree+32*S.e.natDegree < 30*2097152) : Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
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
  omega
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]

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
   S.J=J ∧ S.e=e ∧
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
 refine ⟨S,a,frame,rfl,rfl,vd,de,?_⟩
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
  (30*2097152≤991*U.natDegree+4*B.den.natDegree ∧ (U.natDegree≤63472 ∨ 63488≤U.natDegree)) ∨
  96*Mass (A.secondG B) U sites ≤ 2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,sj,se,dy,dz,bound⟩:=uC8q A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases d:30*2097152≤991*U.natDegree+4*B.den.natDegree
 ·have top:=f.top
  exact .inl ⟨d,by omega⟩
 right
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have l1:(linear emb low3).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide +kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 have cut:=uAny.uBkn f dn l1 (by omega)
 have le:=bound _ (f.witness cut)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
section
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
abbrev I := Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I → F[X]:=
 orbit 5 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err (i j:ℕ):F:=
 (if i=j then x^(2^j) else 0) + (if i=j+1 then y^(2^j) else 0)
theorem extract (q:F[X]) (dq:q.natDegree≤2) (i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[←pow_mul,←pow_add]
 have co (n:ℕ): (q^(2^(9+j))).coeff (n*2^(9+j)) = q.coeff n^(2^(9+j)):=by
  rw[←map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,←Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)≤2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[←pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet (q:F[X]) (dq:q.natDegree≤1) (j:Fin 3) (k:ℕ) (le:3≤k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val≤2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base (q:F[X]) (dq:q.natDegree≤1) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6):
 ∑ j,v j*η (dot 3 w (labels 5 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 3 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,←ui0]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,←ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,←ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset : I → ℕ → F
 | .inl j,k => err x y k j.val
 | .inr _,_ => 0
def fixTerm (k:ℕ) (w:List BF64) (j:I):BF64 :=
 dot 3 w (labels 5 2 low7 high7 j) + atIndex (labels 5 2 low7 high7 j) (9+k)
theorem late (q:F[X]) (dq:q.natDegree≤1) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64) (len:w.length=6) (k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X] => p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,←Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,←mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q (show q.natDegree≤2 by omega),offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983]
private theorem eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592]
private theorem eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0, 0, elt 13853645106257191410, elt 17908870440224204909, elt 2969542794763813517, elt 11875116620339056907, elt 789391445589156737, elt 15286385353061923909, elt 13060815038639359912, elt 7752938063327597967, elt 16851890254278694235]
private theorem eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0, 0, 0, elt 8090118790907838002, elt 4959244458758202839, elt 8853641157121574737, elt 12242529151800618435, elt 1728827783438920413, elt 4512669367666593824, elt 13240499667915595434, elt 14980625566574664329, elt 6907510793186970840]
private theorem eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0, 0, 0, 0, elt 15421980679815327348, elt 11593156244546491913, elt 15127147055285575873, elt 13514467798652784003, elt 6616145302695307258, elt 7303409578921105435, elt 16394756586811552425, elt 8574937998528191147, elt 12399655958283915419]
private theorem eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[0, 0, 0, 0, 0, elt 7754372533180802193, elt 13264873530831956743, elt 3101026369605225883, elt 13021247369752489007, elt 13592192480479955076, elt 15684627645196249669, elt 6369380413215208448, elt 15246391253545447221, elt 18029136022333988020]
private theorem eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide +kernel
private def c6:List BF64:=[elt 7749400760350612682, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide +kernel
private def c7:List BF64:=[0, elt 10350846048616532803, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide +kernel
private def c8:List BF64:=[0, 0, elt 10831700162888645672, elt 12520946048692256141, elt 6499741950313146293, elt 3163616784797158899, elt 8108592117424070881, elt 16764069514853605424, elt 15602645750351760181, elt 10193398186043413672, elt 11578650651619446560, elt 11082109901165224450, elt 644677884509234062, elt 4824954489184847634, 1]
private theorem eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide +kernel
def d0:List BF64:=[elt 2817061605449980996, elt 17722141895798107560, elt 11039098411760585525, elt 17885305454856927762, elt 993004297884358695, elt 2476045340598209967]
theorem uAbG: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem uAbH: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbI: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbJ: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbK: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbL: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbM: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 5284873151058028868:=by rw[eqc6];decide +kernel
theorem uAbN: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9661241923344332626:=by rw[eqc7];decide +kernel
theorem uBgu: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 3111936117581452816:=by rw[eqc8];decide +kernel
def d1:List BF64:=[elt 11495960054171013403, elt 2926246750283172080, elt 9584419636225239491, elt 5887166232216646059, elt 755729082980717301, elt 17215948568925636656]
theorem uAbW: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbX: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem uAbY: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbZ: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAba: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbb: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbc: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 4525450624038210117:=by rw[eqc6];decide +kernel
theorem uAbd: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 11295569835831173907:=by rw[eqc7];decide +kernel
theorem uBg5: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 16286818541440127772:=by rw[eqc8];decide +kernel
def d2:List BF64:=[elt 18094521896772793523, elt 16053800509329014518, elt 7411084271384759019, elt 891803248286454122, elt 16638553990217161713, elt 4851223692897429452]
theorem uAbe: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbf: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbg: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem uAbh: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAbi: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbj: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbk: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 3075520479859117194:=by rw[eqc6];decide +kernel
theorem uAbl: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9116415853257201863:=by rw[eqc7];decide +kernel
theorem uBg6: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4826219093100286082:=by rw[eqc8];decide +kernel
def d3:List BF64:=[elt 2663646386786808592, elt 3191301254807640848, elt 8004030357071917926, elt 6499275423658556158, elt 11598233845934866017, elt 9553794931217901415]
theorem uAbm: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbn: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbo: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbp: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem uAbq: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAbr: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAbs: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 17722049729336737113:=by rw[eqc6];decide +kernel
theorem uAbt: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 4149211038770109193:=by rw[eqc7];decide +kernel
theorem uBg7: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4679455265279132497:=by rw[eqc8];decide +kernel
def d4:List BF64:=[elt 18433290188736443679, elt 7467104880084782803, elt 7773839434506300972, elt 14007524289050543001, elt 1091723733646717255, elt 16036725530377268220]
theorem uAbu: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAbv: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAbw: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAbx: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAby: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem uAbz: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem uAb0: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 9152781441111352397:=by rw[eqc6];decide +kernel
theorem uAb1: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 5843246549007903139:=by rw[eqc7];decide +kernel
theorem uBg8: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 5183357211619902678:=by rw[eqc8];decide +kernel
def d5:List BF64:=[elt 7158511831708217029, elt 13428079325118279368, elt 18178919634472161459, elt 107321920677606897, elt 9237920825127084512, elt 17878807732042717854]
theorem uAb2: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem uAb3: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem uAb4: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem uAb5: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem uAb6: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem uAb7: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5)) = 1:=by rw[eqc5];decide +kernel
theorem uAb8: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 15160021135821277531:=by rw[eqc6];decide +kernel
theorem uAb9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 861329631678935818:=by rw[eqc7];decide +kernel
theorem uBg9: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 13094298359622854814:=by rw[eqc8];decide +kernel
def d6:List BF64:=[elt 4309449264596855063, elt 10675649042813792712, elt 3652530907629055638, elt 1001496405665736394, elt 16020256046263603324, elt 2450876924697797187]
theorem uAcA: fixTerm 0 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcB: fixTerm 0 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcC: fixTerm 0 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcD: fixTerm 0 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcE: fixTerm 0 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcF: fixTerm 0 d6 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcG: fixTerm 0 d6 (Sum.inr 0) = elt 4800830744747395550:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcH: fixTerm 0 d6 (Sum.inr 1) = elt 17791334446332098663:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhA: fixTerm 0 d6 (Sum.inr 2) = elt 17519912406079907498:=by rw[fixTerm,eqc8];decide +kernel
def d7:List BF64:=[elt 470043548571963408, elt 9704161005004829447, elt 1209131835296808402, elt 8485975395765220888, elt 8792520966285485396, elt 713910408505443653]
theorem uAcI: fixTerm 1 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcJ: fixTerm 1 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcK: fixTerm 1 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcL: fixTerm 1 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcM: fixTerm 1 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcN: fixTerm 1 d7 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcO: fixTerm 1 d7 (Sum.inr 0) = elt 10614108507646113532:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcP: fixTerm 1 d7 (Sum.inr 1) = elt 257664181066501583:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhB: fixTerm 1 d7 (Sum.inr 2) = elt 12353974386161777738:=by rw[fixTerm,eqc8];decide +kernel
def d8:List BF64:=[elt 15835095961199897150, elt 5201313257572121917, elt 873523613788284846, elt 9658673316515833877, elt 502415423415302054, elt 15100082952535280231]
theorem uAcQ: fixTerm 2 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcR: fixTerm 2 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAcS: fixTerm 2 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcT: fixTerm 2 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcU: fixTerm 2 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcV: fixTerm 2 d8 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAcW: fixTerm 2 d8 (Sum.inr 0) = elt 13581380411741142073:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcX: fixTerm 2 d8 (Sum.inr 1) = elt 12713593476838091707:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhC: fixTerm 2 d8 (Sum.inr 2) = elt 10466590573335080916:=by rw[fixTerm,eqc8];decide +kernel
def d9:List BF64:=[elt 17178644252490750391, elt 12519017192447851054, elt 16658918910122819280, elt 2726835337288773885, elt 8348271505711220163, elt 12686985803795184806]
theorem uAcY: fixTerm 3 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAcZ: fixTerm 3 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAca: fixTerm 3 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAcb: fixTerm 3 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAcc: fixTerm 3 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAcd: fixTerm 3 d9 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAce: fixTerm 3 d9 (Sum.inr 0) = elt 3473336957705789380:=by rw[fixTerm,eqc6];decide +kernel
theorem uAcf: fixTerm 3 d9 (Sum.inr 1) = elt 4116110844096889555:=by rw[fixTerm,eqc7];decide +kernel
theorem uBhD: fixTerm 3 d9 (Sum.inr 2) = elt 16275509821378468936:=by rw[fixTerm,eqc8];decide +kernel
def d10:List BF64:=[elt 9001112312016831617, elt 18095556835379389068, elt 3730309563080605026, elt 1687112271908188230, elt 354631342254838786, elt 11633084729287173]
theorem uAbO: fixTerm 4 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uAbP: fixTerm 4 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uAbQ: fixTerm 4 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uAbR: fixTerm 4 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uAbS: fixTerm 4 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uAbT: fixTerm 4 d10 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uAbU: fixTerm 4 d10 (Sum.inr 0) = elt 7998894775474008379:=by rw[fixTerm,eqc6];decide +kernel
theorem uAbV: fixTerm 4 d10 (Sum.inr 1) = elt 17557531421723745544:=by rw[fixTerm,eqc7];decide +kernel
theorem uBgv: fixTerm 4 d10 (Sum.inr 2) = elt 16799278633626733949:=by rw[fixTerm,eqc8];decide +kernel
def d11:List BF64:=[0, 0, 0, 0, 0, 0]
theorem uBgw: fixTerm 5 d11 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem uBgx: fixTerm 5 d11 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem uBgy: fixTerm 5 d11 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem uBgz: fixTerm 5 d11 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem uBg0: fixTerm 5 d11 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem uBg1: fixTerm 5 d11 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem uBg2: fixTerm 5 d11 (Sum.inr 0) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem uBg3: fixTerm 5 d11 (Sum.inr 1) = 0:=by rw[fixTerm,eqc7];decide +kernel
theorem uBg4: fixTerm 5 d11 (Sum.inr 2) = 1:=by rw[fixTerm,eqc8];decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
end
