import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledClear51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root.Shift51
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51 (Wform Draft Raw proportional)
open Family47 (Mi)
open Family47.Span47 Family47.Span47.Square
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
variable {S:KerD45Syzygy D} {f:Twin S} {k:Cool f} {v:Link k}

section

def lineD (C0 L0 H O n:K[X]):K[X]:=C0*O^2*(H*L0*n).derivative

def mult (f:Twin S) (H:K[X]):=f.E*loc (low D)*H

def nativeD (k:Cool f) (C0 L0 H:K[X]):=
  lineD C0 L0 H (loc (off S)) k.n

end
section

end
section

structure State (u:Root v) (C0 L0 H P:K[X]):Prop where
  tn:mult f H≠0
  ae:mult f H*D.gj 2=C0*L0
  line:Ndom*(f.E*H)^2+S.R*(nativeD k C0 L0 H)=delta S*P
  norm:(C0*eval51 Ndom (D.gj 2) (D.gj 1) (D.gj 0) (nativeD k C0 L0 H) P).derivative=0
  ec:(f.E*C0).derivative≠0
  dn:nativeD k C0 L0 H≠0
  charge: ∃ J:K[X],Ndom^2*P^2=loc (off S)^4*
     (H^4*f.E^3*loc (low D)^4*op (D.gj 2) f.κ (Ndom*D.gj 0)+
      (f.E*loc (low D)*k.n)^2*J^2)

variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)

private theorem scalePoly51 {N a b c E R d P δ:K[X]}
    (eq:N*E^2+R*d=δ*P):
    δ^4*polyF a b c d P=d^4*polyF a b c δ R+a*N^4*E^8+b*d^2*δ^2*N^2*E^4:=by
  rw [show δ^4*polyF a b c d P=a*(δ*P)^4+b*d^2*δ^2*(δ*P)^2+c*d^4*δ^4 by unfold polyF;ring,
    ←eq,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  unfold polyF
  ring

omit [CharP F 2] in
theorem highPoly51 {P d E:K[X]} (u:Root v)
    (line:Ndom*E^2+S.R*d=delta S*P) (ts:v4 i x (loc (highPlaneSites S))=1)
    (dd:v4 i x (delta S)=0)
    (hn:polyF (D.gj 2) (D.gj 1) (D.gj 0) d P≠0):
    3≤ v4 i x (polyF (D.gj 2) (D.gj 1) (D.gj 0) d P):=by
  have vn:=vnode i x
  have vs:=vsplit i x S
  have l:=vnn i x (loc (low D))
  have o:=vnn i x (loc (off S))
  have vb:At4 i x (D.gj 1) 1:=by
    intro bn
    have q:=congrArg (v4 i x) f.mm
    rw [vmul i x bn (pow_ne_zero _ (loc_nonzero _)),vmul i x ndomN f.m0,
        vpow i x (loc_nonzero _)] at q
    have:=vnn i x f.m
    omega
  have vx:At4 i x ((delta S)^4*polyF (D.gj 2) (D.gj 1) (D.gj 0) d P) 3:=by
    rw [scalePoly51 line,show polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=_ from u.pf]
    apply At4.add
    · apply At4.add
      · exact ((a40 i x _).mul ((((Fourth47.a4 i x _).pow 3).mul (a40 i x _)))).weaken (by omega)
      · exact (((a40 i x _).mul ((Fourth47.a4 i x _).pow 4)).mul (a40 i x _)).weaken (by omega)
    · exact ((((vb.mul (a40 i x _)).mul (a40 i x _)).mul ((Fourth47.a4 i x _).pow 2)).mul
         (a40 i x _)).weaken (by omega)
  have h:=vx (mul_ne_zero (pow_ne_zero 4 (delta_nonzero S)) hn)
  rw [vmul i x (pow_ne_zero 4 (delta_nonzero S)) hn,vpow i x (delta_nonzero S)] at h
  omega

variable {u:Root v} {C0 L0 H P:K[X]}
omit [CharP F 2] in
theorem n_low (k:Cool f):
    v4 i x (loc (low D))≤ v4 i x k.n:=by
   have h:=k.meb
   have m:At4 i x (Ndom*f.E*D.gj 1*loc (low D)^2)
       (v4 i x Ndom+2*v4 i x (loc (low D))):=by
     exact ((((Fourth47.a4 i x Ndom).mul (a40 i x f.E)).mul (a40 i x _)).mul
       ((Fourth47.a4 i x (loc (low D))).pow 2)).weaken (by omega)
   rw [h] at m
   have a:=m (pow_ne_zero 2 (mul_ne_zero ndomN k.nn))
   rw [vpow i x (mul_ne_zero ndomN k.nn),vmul i x ndomN k.nn] at a
   have b:=vnode i x
   omega

end
section

variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F)

end
section

variable {F:Type*} [Field F] (i:K→+*F) (x:F)

variable [CharP F 2]

omit [CharP F 2] in
private theorem oddDenom {a:K[X]} (an:a≠0):
    ∃Y0:ℤ,v4 i x a+v4 i x (denominator a)=2*Y0:=by
   obtain ⟨dn,m⟩:=denominator_nonzero_and_relation a an
   have d:(a*denominator a).derivative=0:=by
     rw [derivative_mul]
     linear_combination m+a*(denominator a).derivative*CharTwo.two_eq_zero (R:=K[X])
   obtain ⟨P,hP⟩:=(derivative_eq_zero_iff_sq _).mp d
   have pn:P≠0:=by
     intro z
     apply mul_ne_zero an dn
     rw [hP,z,sq,zero_mul]
   refine ⟨v4 i x P,?_⟩
   rw [←vmul i x an dn,hP,vpow i x pn]
   simp

end
section

end
section

end
section

end
section

structure Caps (f:Twin S) (T:K[X]):Prop where
  tn:T≠0
  tb:T.natDegree≤(loc (low D)).natDegree+f.E.natDegree+3300
  limit:37*cost D+51*f.E.natDegree+57*(D.n0+D.n1)+12*(tags47 D).card ≤
    10315670+6*(denominator (D.gj 2)).natDegree
  unpaid: ¬ FourthRow47 D
  tail:abTail48 D

variable {T:K[X]}

end
section
structure Data51 (f:Twin S) (w4 w3 w2 w1 w0 M T:K[X]):Prop where
  d4:w4.natDegree≤ cost D+2*T.natDegree
  d3:w3.natDegree≤1048575+(cost D+2*T.natDegree)
  d2:w2.natDegree≤2097150+(cost D+2*T.natDegree)
  d1:w1.natDegree≤3145725+(cost D+2*T.natDegree)
  d0:w0.natDegree≤4194300+(cost D+2*T.natDegree)
  mn:M∣Ndom
  mb:M∣D.gj 1
  md:IsCoprime M (delta S)
  ordinary:M∣delta S*w2+S.R*w3
  many:2089152≤ M.natDegree+(loc (low D)).natDegree+
      (loc (off S)).natDegree+(tags47 D).card

theorem sqDegree (T a:K[X]):
    (T^2*a).natDegree≤2*T.natDegree+a.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow]

theorem sqDeriv (T a b:K[X]):((T^2*a)*(T^2*b)).derivative=T^4*(a*b).derivative:=by
  rw [show (T^2*a)*(T^2*b)=T^4*(a*b) by ring,derivative_mul (f:=T^4),
      derivative_fourth,zero_mul,zero_add]

end
end
end Twin.Cool.Link.Root.Shift51
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
