import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ShortOct72
set_option Elab.async false
set_option linter.all false
section ProofsAffineRatio72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => Ou
variable {Ws M U f XP:FractionRing (Polynomial F)}
lemma M7N {l:ℕ} (s:Split Ws) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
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
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end ProofsAffineRatio72
section ProofsOctBounds72
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.Oct72
open Polynomial ubQ
open scoped Classical Matrix
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => Ou
variable {M P Q W Ws U f:FractionRing F[X]}
theorem M5K (x:F) (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (p0:0<=ord x P) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P):
    ord x M%8<=1/\ ord x M/8<=ord x Q/\ ord x M/8<=ord x W:=by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=ugV x mn dm
  rw[wt,Vj x wn] at o
  have qp:M+W^8*P≠0:=qt ▸ pow_ne_zero _ qn
  have lo:=ulG x mn (mul_ne_zero (pow_ne_zero 8 wn) pn) qp
  rw[<-qt,Vj x qn,Tp x (pow_ne_zero 8 wn) pn,Vj x wn] at lo
  norm_num at o lo
  have upper:min (8*ord x Q) (8*ord x W+ord x P)<=ord x M:=by
    have rev:Q^8+W^8*P=M:=by rw[qt,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have pm:=ulG x (pow_ne_zero 8 qn) (mul_ne_zero (pow_ne_zero 8 wn) pn)
      (show Q^8+W^8*P≠0 by rwa[rev])
    rw[Vj x qn,Tp x (pow_ne_zero 8 wn) pn,Vj x wn,rev] at pm
    norm_num at pm
    omega
  clear * - o lo upper p0
  omega
theorem SBd (mn:M≠0) (pn:P≠0) (qn:Q≠0) (wn:W≠0)
    (pd:Mb P<64) (wt:∂ M=W^8) (qt:Q^8=M+W^8*P):
    8*Mb Q<=Mb M+63/\ 8*Mb W<=Mb M:=by
  have dm:∂ M≠0:=by rw[wt];exact pow_ne_zero _ wn
  have o:=ujh _ dm
  rw[wt,udA wn] at o
  have qp:M+W^8*P≠0:=by rw[<-qt];exact pow_ne_zero _ qn
  have lo:=ukm qp
  rw[<-qt,udA qn,uc8 (pow_ne_zero 8 wn) pn,
    udA wn] at lo
  norm_num at o lo
  omega
structure GSM (Ws f Q W T V:E):Prop where
  deg:8*Mb (Q+T^8*W)<=Mb (Ws*f)+63/\ 8*Mb W<=Mb (Ws*f)
  site:∀ x:F,let m:=ord x (Ws*f)
    m%8<=1/\ m/8<=ord x (Q+T^8*W)/\ m/8<=ord x W
  Wu:∀ x:F,Z5.BHH Ws f x ->let n:=ord x Ws+ord x (f+1)
    n%8<=1/\ n/8<=ord x Q/\ n/8<=ord x (W+V^8)
theorem M8v {T V:E} (s:Z5.Split Ws) (df:∂ f≠0) (wt:∂ (Ws*f)=W^8) (dw:∂ W≠0)
    (ut:Ws*f/∂ (Ws*f)+Ws/∂ Ws=U^8) (du:∂ U≠0) (pn:P≠0)
    (pr:∀ x:F,0<=ord x P) (pd:Mb P<64) (pt:Ws/∂ Ws=P+(T^8)^8)
    (vt:∂ Ws=(V^8)^8):
    GSM Ws f (U*W) W T V:=by
  have wn:=Z5.nz dw
  have w8:=pow_ne_zero 8 wn
  have un:=Z5.nz du
  have mn:=mul_ne_zero s.nz (Z5.nz df)
  have eq:(U*W)^8=Ws*f+W^8*(Ws/∂ Ws):=by
    rw[mul_pow,<-ut,wt,add_mul,div_mul_cancel₀ _ w8,mul_comm (Ws/∂ Ws)]
  have v8 (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
  have tn:U*W+T^8*W≠0:=by
    rw[<-add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.Dz5 (v8 T)];exact du)) wn
  have eq':(U*W+T^8*W)^8=Ws*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.DZU]
    change (U*W)^8+(T^8*W)^8=_
    rw[eq,pt,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine ⟨SBd mn pn tn wn pd wt eq',fun x=>M5K x mn pn tn wn (pr x) wt eq',?_⟩
  intro x Wu
  obtain ⟨en,_,ny,_,_⟩:=Wu
  have wv:W+V^8≠0:=Z5.nz (by rw[Z5.Dz5 (v8 V)];exact dw)
  have pn':=div_ne_zero s.nz s.dy
  have p0:0<=ord x (Ws/∂ Ws):=by rw[AOi x s.nz s.dy,ny,sub_zero];exact en
  have fn:f+1≠0:=Z5.nz (by rw[Z5.Dz5 Z5.derivative_one];exact df)
  have K2:∂ (Ws*(f+1))=(W+V^8)^8:=by
    rw[mul_add,mul_one,ufR,wt,vt]
    exact (Z5.DZU W (V^8) 3).symm
  have qn':(U*W)^8=Ws*(f+1)+(W+V^8)^8*(Ws/∂ Ws):=by
    have et:(W+V^8)^8=W^8+∂ Ws:=by rw[vt];exact Z5.DZU W (V^8) 3
    rw[et,add_mul,mul_div_cancel₀ _ s.dy,mul_add Ws f,mul_one,eq]
    rw[add_assoc (Ws*f),add_comm _ Ws,<-add_assoc Ws,CharTwo.add_self_eq_zero,zero_add]
  have h:=M5K x (mul_ne_zero s.nz fn) pn' (mul_ne_zero un wn) wv p0 K2 qn'
  rw[Tp x s.nz fn] at h
  exact h
end ProximityPrize.SubmissionBinaryLower.T60.Oct72
end
end ProofsOctBounds72
