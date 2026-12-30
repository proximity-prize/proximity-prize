import ProximityPrize.SubmissionBinaryLower.SingleRatio72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => Ou
variable {Ws M f W:FractionRing (Polynomial F)} {l:ℕ}
def usl (Qm:Bool) (m q:ℤ):Prop:=
 if Qm then m%2=0 \/(m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4)<=q
private lemma K5 {m a b:ℤ} (sm:l<3)
 (low:m-m%2<=(2:ℤ)^l*a) (hi:a-a%2<=b):
 max (m-m%8) (m+2-(m+2)%8-4)<=(2:ℤ)^l*b:=by
 rw[max_le_iff]
 interval_cases l<;>norm_num at* <;>omega
private lemma K3 (mn:M≠0) (sm:l<4)
 (de:∂ M=W^(2^l)) (dw:∂ W≠0) (x:F):
 usl (decide (l=3)) (ord x M) ((2:ℤ)^l*ord x (∂ W)):=by
 have wn:=nz dw
 have dm:∂ M≠0:=by rw[de];exact pow_ne_zero _ wn
 unfold usl
 split
 .rename_i h
  have eq:l=3:=of_decide_eq_true h
  by_cases ht:ord x M%2=0
  .exact Or.inl ht
  have a:=(uq2 x mn (by omega)).2
  rw[de,Vj x wn,eq] at a
  norm_num at a
  omega
 .rename_i h
  have hl:l≠3:=by intro eq;exact h (decide_eq_true eq)
  have a:=ugV x mn dm
  rw[de,Vj x wn,Nat.cast_pow,Nat.cast_ofNat] at a
  exact K5 (by omega:l<3) a (ugV x wn dw)
def Msm (Ws f:E):Prop:=
 ∃ (Qm:Bool) (zh:E),Mb zh<=0/\
  (∀ x:F,usl Qm (ord x (Ws*f)) (ord x zh+ord x (Ws*f)))/\
  (∀ x:F,BHH Ws f x ->usl Qm (ord x Ws+ord x (f+1)) (ord x zh+ord x Ws))/\
  (Qm=true ->H9l Ws f \/EHh Ws f)
private lemma uju (s:Split Ws) (df:∂ f≠0) (sm:l<4)
 (de:∂ (Ws*f)=W^(2^l)) (dw:∂ W≠0)
 (pick:l=3 ->H9l Ws f \/EHh Ws f):Msm Ws f:=by
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Ws*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have K2:=pow_ne_zero (2^l) dw
 refine ⟨decide (l=3),(∂ W)^(2^l)/(Ws*f),?_,?_,?_,fun q=>pick (of_decide_eq_true q)⟩
 .have a:=ujh (Ws*f) dm
  have b:=ujh W dw
  rw[de,udA wn] at a
  rw[ufz K2 mn,udA dw]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega:Mb (∂ W)<=Mb W) (by positivity)) (by omega))
 .intro x
  rw[AOi x K2 mn,sub_add_cancel,Vj x dw,Nat.cast_pow,Nat.cast_ofNat]
  exact K3 mn sm de dw x
 rintro x ⟨_,_,_,hu,_⟩
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de':∂ (Ws*(f+1))=(W+V)^(2^l):=by
  rw[DZU,<-hv,<-de,mul_add,mul_one,ufR]
 have dz:∂ (W+V)=∂ W:=Dz5 dv
 have dn:∂ (W+V)≠0:=by rw[dz];exact dw
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have low:=K3 (mul_ne_zero s.nz (nz fn)) sm de' dn x
 rw[Tp x s.nz (nz fn),dz] at low
 rw[AOi x K2 mn,Tp x s.nz (nz df),hu,_root_.add_zero,sub_add_cancel,
    Vj x dw,Nat.cast_pow,Nat.cast_ofNat]
 exact low
def LE1 (Ws f T:E):Prop:=
 ((∀x:F, -4<=ord x T)/\ Mb T<= -2) \/
 ((∀x:F,ord x (Ws*f)%8<=1)/\ Mb T<= -8)
private theorem K4 (s:Split Ws) (mn:Ws*f≠0) (dm:∂ (Ws*f)≠0)
    (R:E) (eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=R^(16:ℕ))
    (sm:l<4) (de:∂ (Ws*f)=W^(2^l)) (dw:∂ W≠0):
    LE1 Ws f ((∂ W/W)^(2^l)):=by
 have wn:=nz dw
 have ln:=div_ne_zero dw wn
 have bound:=utG wn dw
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply dw
  rw[<-de]
  exact uzS (ABB (Ws*f))
 have degree:Mb ((∂ W/W)^(2^l))<= -((2:ℤ)^l):=by
  rw[udA ln,Nat.cast_pow,Nat.cast_ofNat]
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left bound (show 0<=(2:ℤ)^l by positivity)
 by_cases ZU:l=3
 .subst l
  right
  constructor
  .intro x
   have b:=IEi mn dm x
   have d:=M8s s _ R eq (div_ne_zero mn dm) x
   rw[AOi x mn dm,de,Vj x wn,Nat.cast_pow,Nat.cast_ofNat] at b d
   norm_num at b d
   by_cases neg:ord x (Ws*f)-8*ord x W<0
   .obtain ⟨k,hk⟩:=d (by omega)
    omega
   omega
  .norm_num at degree ⊢
   exact degree
 left
 have small:l=1 \/l=2:=by omega
 constructor
 .intro x
  have lower:=ugV x wn dw
  rw[Vj x ln,AOi x dw wn,Nat.cast_pow,Nat.cast_ofNat]
  rcases small with h|h<;>rw[h]<;>norm_num<;>omega
 .rcases small with h|h<;>subst l<;>norm_num at degree ⊢<;>omega
theorem O5l (s:Split Ws) (df:∂ f≠0) (tw:∀x:F,ord x (Ws*f)%4<=1):
 (∃R:E,∂ (Ws*f)=R^(2^4)) \/
 ∃ T:E,Mb T<=0/\
   ((Lbj Ws f T/\ Msm Ws f) \/(Second Ws f T/\ LE1 Ws f T)):=by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Ws*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 .exact Or.inl ⟨R,dr⟩
 have dm:∂ (Ws*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Ws*f/∂ (Ws*f)+Ws/∂ Ws) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 .have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have KX:=fun x=>MrE s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨⟨KX,?_⟩,K4 s mn dm R dr sm de dw⟩⟩
  .rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨MrF s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact LKH s df dm sm de dw x ey eu uy fu nh (KX x)
 refine ⟨_,M3L s mn dm hs eq du,Or.inl ⟨⟨JrC s mn dm hs eq du,?_⟩,uju s df sm de dw (by intro il;subst l;exact O03 s df de dw hs eq du)⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact LHi s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
