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
variable {Ws M U:FractionRing (Polynomial F)} {l:Nat}
lemma SiJ (s:Split Ws) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0):
 Mb ((∂ U)^(2^l)/(M/∂ M))<=0:=by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=AHX s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=JqT mn dm
 rw[ufz (pow_ne_zero _ du) an,udA du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l<;>norm_num at* <;>omega
lemma M3M (s:Split Ws) (mn:M≠0) (dm:∂ M≠0) (sm:l<3)
 (eq:M/∂ M+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M)):
 -(ord x M%8)<=ord x ((∂ U)^(2^l)/(M/∂ M)):=by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=AHX s _ (by omega:l<4) eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,Vj x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=IEi mn dm x
 have r:=reg x
 rw[AOi x (pow_ne_zero _ du) an,Vj x du,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[AOi x mn dm] at tr lo ⊢
 clear * - sm tr b lo r h8
 interval_cases l<;>norm_num at* <;>omega
variable {f:FractionRing (Polynomial F)}
lemma SiK (s:Split Ws) (df:∂ f≠0) (dm:∂ (Ws*f)≠0) (sm:l<3)
 (eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Ws) (eu:ord x Ws<=1) (uy:ord x (∂ Ws)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) (h8:8∣ord x (∂ (Ws*f))):
 let y:=ord x ((∂ U)^(2^l)/(Ws*f/∂ (Ws*f)))
 let D:=ord x (∂ f/f)
 let e:=ord x Ws
 ∀g:ℤ,32∣g ->D+e-4<=y/\ (g-e<=y \/2*D-g+3*e<=y):=by
 dsimp only
 intro g gd
 have mn:=mul_ne_zero s.nz (nz df)
 by_cases pos:0<ord x Ws+ord x (∂ f/f)
 .obtain ⟨unit,ord⟩:=HCx s df dm x uy fu pos
  rw[eq,Vj x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[AOi x (pow_ne_zero _ du) (div_ne_zero mn dm),
     Vj x du,AOi x mn dm,unit,
     Tp x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have low:=ugV x (nz du) du
  clear * - sm ord low gd
  interval_cases l<;>norm_num at* <;>omega
 have lo:=DE8 df x fu
 have bound:=M3M s mn dm sm eq du x h8
 rw[Tp x s.nz (nz df),fu,_root_.add_zero] at bound
 omega
def H9l (Ws f:E):Prop:=
 ∃ L:E,Mb L<=0/\
   (∀x:F, -((ord x (Ws*f))%8)<=ord x L)/\
   (∀x:F,BHH Ws f x ->
     let D:=ord x (∂ f/f)
     let e:=ord x Ws
     ∀g:ℤ,32∣g ->D+e-4<=ord x L/\ (g-e<=ord x L \/2*D-g+3*e<=ord x L))
def EHh (Ws f:E):Prop:=
 ∃ W U:E,∂ (Ws*f)=W^8/\ ∂ W≠0/\ (Ws*f)/∂ (Ws*f)+Ws/∂ Ws=U^8/\ ∂ U≠0
lemma O03 {W:E} {h:ℕ} (s:Split Ws) (df:∂ f≠0)
 (de:∂ (Ws*f)=W^8) (dw:∂ W≠0) (hs:h<4)
 (eq:Ws*f/∂ (Ws*f)+Ws/∂ Ws=U^(2^h)) (du:∂ U≠0):
 H9l Ws f \/EHh Ws f:=by
 by_cases h3:h=3
 .subst h
  exact Or.inr ⟨W,U,de,dw,eq,du⟩
 have sm:h<3:=by omega
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Ws*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have h8 (x:F):8∣ord x (∂ (Ws*f)):=by
  rw[de,Vj x wn]
  norm_num
 left
 refine ⟨_,SiJ s mn dm hs eq du,fun x=>M3M s mn dm sm eq du x (h8 x),?_⟩
 rintro x ⟨ey,eu,uy,fu,nh⟩
 exact SiK s df dm sm eq du x ey eu uy fu nh (h8 x)
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
