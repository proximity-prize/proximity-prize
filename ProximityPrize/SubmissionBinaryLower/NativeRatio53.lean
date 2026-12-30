import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
local notation "∂" => Ou
private theorem K2 {u:G} (un:u≠0) (ev:∀ x:L,ord x u%2=0):∂ u=0:=by
 by_contra KG
 let s:=support u∪support (∂ u)
 have h (v:G) (hc:support v⊆s):(∑ x∈s,ord x v)=Mb v:=
  ujp v s (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
 have cmp:Mb u<=Mb (∂ u):=by
  rw[<-h u Finset.subset_union_left,<-h (∂ u) Finset.subset_union_right]
  apply Finset.sum_le_sum
  intro x _
  simpa only [ev x,sub_zero] using ugV x un KG
 have drop:=ujh u KG
 omega
def IDZ (flag:Bool) (n:ℤ):ℤ:=if flag then n/4 else 0
def Jra (flag:Bool) (R T w:ℤ):Prop:=
 if flag then ∃ u:ℤ,2*u=R-T/\T+u-u%2<=w else (R-T)%4=0
theorem Sic {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (t:AML) (ev:A.P=0→t=.quotient->∀ x:L,(ord x (ext R)+ord x (ext T))%2=0):
  ∃ (flag:Bool) (w:G),w≠0/\
   Mb w<=IDZ flag ((Ym.Aaa D s-2097152)/2+2*Mb T)/\
   (A.P=0→t=.quotient->∀ x:L,Jra flag (ord x (ext R)) (ord x (ext T)) (ord x w)):=by
 by_cases pass:A.P=0/\t=.quotient
 .have rn:=(_root_.map_ne_zero ext).mpr Rn
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have flat:∂ (ext R*ext T)=0:=by
   apply K2 (mul_ne_zero rn tn)
   intro x
   rw[Tp x rn tn]
   exact ev pass.1 pass.2 x
  obtain ⟨U,ue⟩:=JqU (ext R) (ext T) tn flat
  have un:U≠0:=fun z=>div_ne_zero rn tn (by rw[<-ue,z,zero_pow (by decide)])
  have eo (x:L):ord x (ext R)-ord x (ext T)=2*ord x U:=by
   rw[<-AOi x rn tn,<-ue,Vj x un]
   rfl
  by_cases du:∂ U=0
  .refine ⟨false,1,one_ne_zero,?_,fun _ _ x=>?_⟩
   .change Mb (1:G)<=0
    exact le_of_eq (by simpa using udA (one_ne_zero:(1:G)≠0) 0)
   .change (ord x (ext R)-ord x (ext T))%4=0
    have u2:=Bxu un du x
    rw[eo]
    clear * - u2
    omega
  obtain ⟨td,rd⟩:=A.u2l Tn norm
  have tl:4*Mb (ext T)<=Ym.Aaa D s-2097152:=by
   rwa [uec jK _ Tn]
  have rl:ext R+ext (KT A.nu)*ext T=0 \/
    4*Mb (ext R+ext (KT A.nu)*ext T)<=Ym.Aaa D s-2097152:=by
   rw[<-map_mul,<-map_add]
   by_cases zero:R+KT A.nu*T=0
   .left;rw[zero,map_zero]
   right
   rw[uec jK _ zero]
   exact rd.resolve_left zero
  have hb:=M5o (ext R) (ext T) (ext (KT A.nu)) U _ tn tl rl (G02 A) ue.symm du
  rw[uec jK _ Tn] at hb
  refine ⟨true,ext T*∂ U,mul_ne_zero tn du,?_,fun _ _ x=>?_⟩
  .change _<=((Ym.Aaa D s-2097152)/2+2*Mb T)/4
   clear * - hb
   omega
  .change ∃ u:ℤ,2*u=ord x (ext R)-ord x (ext T)/\ord x (ext T)+u-u%2<=ord x (ext T*∂ U)
   refine ⟨ord x U,(eo x).symm,?_⟩
   rw[Tp x tn du]
   have h:=ugV x un du
   clear * - h
   omega
 .refine ⟨false,1,one_ne_zero,?_,fun he ht=>False.elim (pass ⟨he,ht⟩)⟩
  change Mb (1:G)<=0
  exact le_of_eq (by simpa using udA (one_ne_zero:(1:G)≠0) 0)
