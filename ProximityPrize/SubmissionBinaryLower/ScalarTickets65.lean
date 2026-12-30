import ProximityPrize.SubmissionBinaryLower.ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.LineH74
import ProximityPrize.SubmissionBinaryLower.LineH73
import ProximityPrize.SubmissionBinaryLower.LineH72
import ProximityPrize.SubmissionBinaryLower.LineH71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.LineG68
import ProximityPrize.SubmissionBinaryLower.LineH70
import ProximityPrize.SubmissionBinaryLower.LineE68
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
set_option Elab.async false
set_option linter.all false
section UnitFourthPrSelect48
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I→K} {g:Model Kc Kl q} {P:K→K[X]} {Az:K→Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K→K[X]} {U V:K[X]} {W:Finset K}
def IA4 {α β:Type} [DecidableEq β] (W:Finset α) (tag:α→β) (O1 mass:α→ℕ) (l c:ℕ):Prop:=
  ∃cohortSet⊆W,90000010000<(cohortSet.image tag).card∧(∀y∈cohortSet,c≤O1 y)∧(∀y∈cohortSet,mass y≤l+10)
theorem Rhn (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
  (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
  (wh:g.WF≤5618604)
  (side:JiF x p B) (pa:udK.ueG S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (DQP:∀z∈W,udD.VJ g.WF g.k (Az z)<82995):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤112051∧D.n0+YX D v.t≤12937∧v.t.natDegree+AKg v u.z≤10000∧
  uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+AKg v u.z)+2*(2401+D.n0+YX D v.t))∧
  (∀ l c:ℕ,l≤D.n0→109760≤D.n0+D.n1+D.n3→
   udI.AOj.uij D (p.r u.z) v.t U (AKg v u.z)
    (2401+l+YX D v.t) c (uwJ D.n0 D.n1 D.n3))∧
  ucl.IZy D v.t (p.r u.z).natDegree U.natDegree (AKg v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧IA4 W u.ARB (fun y=>(udl.O1 u y).natDegree) (udl.mass g Az) l c) false (udl.Dnl u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0):=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨s',_,bt⟩:=side.2 y a.good
 have b:CW8 w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have b':CW8 w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have WU:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
  rw[←bt]
  exact (a.rb.mul_right a.sr.symm).mul_right ch.rt
 have tp:=u.Dtd x hq ch
 let d:=x.d u.z u.hz.mem
 have H:=uez.FpN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have cp:=u.hz.WU
 rw[x.high u.z u.hz.mem] at cp
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 have mir:=uez.ICi u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
 obtain ⟨_,rfl,_,jG,_⟩:=uhr.IBb tp (x.AHN u.z u.hz.mem)
 have du:=natDegree_le_of_dvd (u.u9C x ch a hu ur) u.hz.rn
 have dsp (f:Yx s):p.r u.z^12*U^7∣f.E*f.C0^2:=
  u.SUH b a.mem b' f (x.high u.z u.hz.mem) WU hu ur
 let CZz:=IA4 W u.ARB (fun y=>(udl.O1 u y).natDegree) (udl.mass g Az)
 have extra (l limit ℓ:ℕ) (LC:CZz l limit) (le:ℓ=min d.D.n0 (l+10)):
   G4C s v.t (p.r u.z) U (AKg v u.z) limit ℓ:=by
  obtain ⟨cohortSet,sub,many,MG,mass⟩:=LC
  have Kw:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.US u.z u.hz.mem i
  have lm (y:K) (hy:y∈cohortSet):udl.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min ((udl.DaG (g:=g) (y:=y) Az).trans (ucg.ueQ d Kw).1.ge) (mass y hy)
  exact u.Rg0 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit MG wh hu ur hc pa s tp un du cp dsp (fun y h=>DQP y (sub h))
 --One family of residue Eqx is A4H for every label left by
 --the first test. The short branch only needs the original HZn.
 have FDn (l limit ℓ:ℕ) (LC:CZz l limit) (le:ℓ=min d.D.n0 (l+10))
   (c AB3:ℕ) (GWF:u8W s v.t (p.r u.z) U (AKg v u.z) limit ℓ→False):
   GBg s v.t (p.r u.z) U (AKg v u.z) c d.D.n0 AB3 (udl.Dnl u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0 c AB3):=by
  intro f fc rd AQr lim gate fl
  have M5:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.US u.z u.hz.mem i
  have bound71 (y:K):udl.mass g Az y≤d.D.n0:=
   (udl.DaG (g:=g) (y:=y) Az).trans (ucg.ueQ d M5).1.ge
  by_cases wz:uwL p=0
  ·obtain ⟨cohortSet,sub,many,MG,mass⟩:=LC
   have lm (y:K) (hy:y∈cohortSet):udl.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min (bound71 y) (mass y hy)
   exact False.elim (GWF (u.Rg2 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit MG wh hu ur hc pa s tp un du cp dsp (fun y h=>DQP y (sub h)) fl wz))
  intro T₇₁ sub many MG back
  exact u.Rg1 (W:=T₇₁) x hq ch (fun y _=>bound71 y) (fun i hi=>all i (sub hi)) many
    le_rfl c MG wh hu ur hc pa s tp un du cp dsp (fun y h=>DQP y (sub h)) back fl wz f fc rd AQr lim gate
 obtain ⟨sm,led⟩:=uhr.Rh6 t tp (p.r u.z) U (AKg v u.z) du jG CZz H extra (udl.Dnl u W (udl.mass g Az) (x.d u.z u.hz.mem).D.n0) FDn (by
  obtain ⟨f,fc,_⟩:=t
  exact uhr.Mrh f fc tp (u.Dbs x hq ch.rt) (x.AHN u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain ⟨f,fc,_⟩:=t
  exact uhr.Mrg f fc tp (u.Dbs x hq ch.rt) (x.AHN u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have LXa:=ulf (x.d u.z u.hz.mem).D tp.tn
 have Mp:=led.few
 obtain ⟨dt65,_⟩:=t.Et7
 obtain ⟨f,fc,no75,_,sh,_⟩:=t
 have nd:=uhr.Mrg f fc tp (u.Dbs x hq ch.rt) (x.AHN u.z u.hz.mem)
   (u.uw8 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir
 have eq:N47.H d.D=cost d.D+4194300:=by
  have z:=d.D.ARc
  norm_num[wY] at z
  unfold N47.H cost wY
  omega
 let δ:=(Px (d.D.gj 2)).natDegree
 let r:=(p.r u.z).natDegree
 let h:=v.t.natDegree
 let i:=AKg v u.z
 let j:=YX d.D v.t
 have LI:12*(r:ℤ)+18*h+18*i+11*d.D.n3+5*j+2097166≤
   7*(cost d.D:ℤ)+8*((d.D.n0:ℤ)+d.D.n1):=by
  clear * - nd
  unfold r h i j d
  omega
 have LR:(j:ℤ)≤h:=by exact_mod_cast LXa
 have dt':(δ:ℤ)≤cost d.D:=by exact_mod_cast dt65
 have L9:1000000*(cost d.D:ℤ)+2460846*(d.D.n0:ℤ)+1230349*(d.D.n1:ℤ)-
   1146553*(d.D.n3:ℤ)-75293*(δ:ℤ)<296483000000:=by
  by_contra RA
  apply no75
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.sK d.D)
  have lo:=d.D.ARc
  unfold cost at RA
  rw [show wY=1048575 from rfl] at RA
  change 5242875≤d.D.Mg+1 at lo
  unfold δ at RA
  clear * - ex lo RA
  unfold d at*
  omega
 have Fm7:h+i≤10000:=by
  clear * - LI dt' L9
  omega
 refine ⟨sm,by omega,Fm7,?_,?_,led⟩
 ·change uz2 (N47.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*(r+h+i)+2*(2401+d.D.n0+j))
  rw[eq]
  right
  have ok:=u9h.Oy6 (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r h i j LI LR dt' L9
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  clear * - ok
  omega
 ·intro l c le hi
  have hs:=u9h.SkL (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r U.natDegree h i j c l
    (ubQ.B9K d.D (p.r u.z) v.t U) (udI.AOj.Cx3 d.D v.t)
    LI (by exact_mod_cast du) LR (by exact_mod_cast le) dt' L9 (by exact_mod_cast hi)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have wt:(cost d.D:ℤ)=(d.D.Mg:ℤ)-5242874:=by
   have z:=d.D.ARc
   unfold cost wY
   norm_num[wY] at z
   omega
  have Mo:(if (109800:ℤ)≤(d.D.n0:ℤ)+d.D.n1+d.D.n3 then (500:ℤ) else 503)=
    uwJ d.D.n0 d.D.n1 d.D.n3:=by
   unfold uwJ
   split_ifs<;>omega
  rw[wt,Mo] at hs
  unfold udI.AOj.uij
  push_cast
  refine hs.trans (le_add_of_nonneg_right (mul_nonneg (by decide) ?_))
  unfold udI.AOj.BNY
  split
  ·exact le_rfl
  exact le_max_left _ _
end vP.AAA.Reduced.Equiv
section
open uc3
open vP.AAA.Reduced.uez
open ube
open ucl
namespace vP.AAA
def JiP:Prop:=
 ∀{D:Mt} {S:Finset K} {q:ℕ} {f:Wz S q} {j:f.vP} {p:j.AAA}
  {z y:K} {m:K[X]} {s:Ra D} {wR:f.ARE},
  Reduced.Equiv.CW8 wR y s→unx s→p.AJK y→p.Ccr z m→
  p.d z y=0→IsCoprime (p.r y) (p.DUb z m)→
  ∀{tP U V:K[X]},uh7 D tP→IsCoprime (p.r y) tP→
  j.h y=U*V→IsCoprime (p.r y) V→U∣p.r y^98000→U.natDegree≤(p.r y).natDegree→
  ∀ix:ℕ,uj3 D ix→upa D (p.r y) tP U ix
end vP.AAA
end
namespace vP.AAA.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K→K[X]} {U V:K[X]} {W:Finset K}
open uc3 uc3.udI uc3.udI.AOj N47 ug2
open ugW (A19 ALf BPA)
local notation "L" => AlgebraicClosure K
variable {A R:K→K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" => N47.ι
variable {M:Finset L} {ABn:Finset I} {E H:Finset K} {G:K[X]} {ρ:K→K}
section
theorem Mvm {α:Type} (T:Finset α) (P:α→K→Prop)
 (h:∀i∈T,∀a b,P i a→P i b→a=b):
 ∃F:Finset K,F.card≤T.card∧∀a∉F,∀i∈T,¬P i a:=by
 let w (i:α):K:=if e:∃a,P i a then e.choose else 0
 refine ⟨T.image w,Finset.card_image_le,?_⟩
 intro a ha i hi p
 have e:∃a,P i a:=⟨a,p⟩
 exact ha (Finset.mem_image.mpr ⟨i,hi,h i hi _ _ (by simpa only [w,dif_pos e] using e.choose_spec) p⟩)
theorem SPo {α:Type} (T:Finset α) (P:α→K→Prop) (n:ℕ)
 (h:∀i∈T,∃F:Finset K,F.card≤n∧∀a∉F,¬P i a):
 ∃F:Finset K,F.card≤T.card*n∧∀a∉F,∀i∈T,¬P i a:=by
 choose! F small ok using h
 refine ⟨T.biUnion F,Finset.card_biUnion_le.trans ?_,?_⟩
 ·exact (Finset.sum_le_sum small).trans (by rw[Finset.sum_const,smul_eq_mul])
 intro a ha i hi
 exact ok i hi a (fun h=>ha (Finset.mem_biUnion.mpr ⟨_,hi,h⟩))
def uzi (x:Pin f w g P Az) (i:I) (a:K):Prop:=
 v.t.eval (BinaryIRSProfile.domain i)≠0∧
 ∃c:K,upD.val (x.d u.z u.hz.mem).D i c∧u.u3o x i a c
theorem S7j (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B):
 ∃F:Finset K,F.card≤(x.d u.z u.hz.mem).D.n0*5∧
  ∀a∉F,∀i∈(Finset.univ.filter fun i=>g.k i=0),¬u.uzi x i a:=by
 let d:=x.d u.z u.hz.mem
 unfold Mt.n0
 rw[d.orders]
 apply SPo
 intro k hk
 have zero:d.D.k k=0:=by rw[d.orders];exact (Finset.mem_filter.mp hk).2
 obtain ⟨T,sz,ok⟩:=upD.few d k
 obtain ⟨F,sm,free⟩:=Mvm T
  (fun c a=>v.t.eval (BinaryIRSProfile.domain k)≠0∧upD.val d.D k c∧u.u3o x k a c)
  (by
   rintro c _ a b ⟨tn,val,ea⟩ ⟨_,_,eb⟩
   by_contra ne
   have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
    rw[denom,eval_mul];exact mul_ne_zero (usH ch.rn k) tn
   have ev:=u.JrF x hq k zn ea eb ne
   rw[ev] at val
   exact SfP d k zero val)
 refine ⟨F,sm.trans sz,?_⟩
 rintro a ha ⟨tn,c,hc,ec⟩
 exact free a ha c (ok _ hc) ⟨tn,hc,ec⟩
theorem u4W (x:Pin f w g P Az) {s:ℕ}
 (graph:udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (AKg v u.z) s)
 (b:AOj H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (AKg v u.z) ABn)
 (real:u.umI A R a i) (hi:i∈H)
 {k:I} (hk:k∈ABn) (UZ:k∈Az a) (free:¬u.uzi x k a):
 (b.d (some (N47.x k))).ugd i=0:=by
 by_cases t:v.t.eval (BinaryIRSProfile.domain k)=0
 ·rw[b.dry _ t,uc7.ugd]
  have e:uc7.blank.Bus i=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro k hk
   exact (Finset.mem_filter.mp hk).2.1
  rw[e,Finset.sum_empty]
 apply uc7.DZY
 by_contra! pos
 let Q:=R i*v.t
 let o:=BinaryIRSProfile.domain k
 have n:Q.eval o≠0:=by
  rw[show Q=R i*v.t from rfl,eval_mul]
  exact mul_ne_zero (usH (graph.base _ hi).2.2.1 k) t
 let c:=(A i).eval o/Q.eval o
 have SP:(A i).eval o=c*Q.eval o:=(div_mul_cancel₀ _ n).symm
 have AQS:=SCh _ k _ _ _ n SP (graph.graph i hi).1 (pos.trans_le (b.low k hk i hi))
 apply free
 refine ⟨t,c,AQS,?_⟩
 obtain ⟨ha,d,na,ra⟩:=real
 have e:(u.ASr a).eval o=c*(u.denom a).eval o:=by
  rw[na,denom,ra,mul_assoc,eval_mul,SP]
  change _=c*(d*Q).eval o
  simp only[Q,eval_mul]
  ring
 rw[ASr,eval_add,eval_mul,u.uuh x ha k UZ] at e
 change (u.denom u.z).eval o*(Kc k+a^q*Kl k)+(v.u u.z a).eval o=c*(u.denom a).eval o at e
 unfold u3o
 change (u.denom a).eval o*c+(v.u u.z a).eval o=(Kc k+a^q*Kl k)*(u.denom u.z).eval o
 rw[mul_comm _ c,←e,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
end
section
def u5T (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2790,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem u8q (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.u5T hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def M4b (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   1200,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem SlJ (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.M4b hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def LSw (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2000,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem Ov3 (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.LSw hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def LSx (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   320,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem Ov4 (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.LSx hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def LSy (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   240,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem Ov5 (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.LSy hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
def LSz (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575):
 B49 L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+AKg v u.z):=by
  rw[bw]
  unfold AKg wY
  omega
 exact ⟨p.AE9.map μ,p.AIo.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2000,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+AKg v u.z,
   natDegree_map_le.trans (udl.DEq u hq).1,natDegree_map_le.trans (udl.DEq u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem Ov6 (hq:q=1∨q=2) (box:ug2.Box) (bw:box.w=1048575) (ad:u.Asm B g a):
 let N:=u.LSz hq box bw
 let G:=(udl.O1 u a).map μ
 G∣N.MG (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:udl.O1 u a∣u.ASr a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.AIo:=p.WU.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[AAA.r,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.ASr a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[ASr,Reduced.u,vP.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
theorem u5F (a:K) (x:L) (ok:ALf x (p.r a)≠0):
 IsCoprime (X-C x) ((udl.O1 u a).map μ):=by
 have h:IsCoprime (X-C x) ((p.r a).map μ):=
   (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun h=>ok (dvd_iff_isRoot.mp h))
 exact h.of_isCoprime_of_dvd_right (Polynomial.map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
theorem Sfv (p:j.AAA) (hq:q=1∨q=2) (M:Finset L):
 ∃F:Finset K,F.card≤M.card∧∀a∉F,∀o∈M,ALf o (p.r a)≠0:=by
 apply Mvm M (fun o a=>ALf o (p.r a)=0)
 intro o _ a b ha hb
 by_contra ne
 exact (((A19 _ _).mp (p.FpH hq ne) o).resolve_left (not_not.mpr ha)) hb
theorem u5X (x:Pin f w g P Az) (hq:q=1∨q=2) (ad:u.Asm B g a)
 (sz:6≤W.card) (i:I) (hi:i∈vA (x.d u.z u.hz.mem).D v.t):i∈Az a:=by
 have h:=(Finset.mem_filter.mp hi).2
 rw[(x.d u.z u.hz.mem).orders] at h
 have t:i∈udl.ON g (normalize v.t):=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
  change (normalize v.t).IsRoot _
  rw[←Polynomial.dvd_iff_isRoot,dvd_normalize_iff,Polynomial.dvd_iff_isRoot]
  exact h.2
 exact (udl.GT8 (x.d a ad.good.mem) (udl.Au5 u x hq ad.mem ad.st) i t W sz).1
end
section
theorem S11 {j:K} (ha:a∈u.V) (hi:i∈u.V)
 (tag:u.ARB a=u.ARB i) (WU:IsCoprime (A j) (R j))
 (pr:∃d:K[X],u.ASr i=d*A j∧p.r i=d*R j):u.umI A R a j:=by
 obtain ⟨d,na,ra⟩:=pr
 have nd:d*R j≠0:=ra ▸ (u.good i hi).rn
 have dn:=left_ne_zero_of_mul nd
 have rn:=right_ne_zero_of_mul nd
 have e:=(u.tags ha hi).mp tag
 rw[denom,denom,ra,na] at e
 have z:u.ASr a*R j=A j*p.r a:=by
  apply mul_left_cancel₀ (mul_ne_zero dn v.tn)
  linear_combination e
 have dvd:R j∣p.r a:=WU.symm.dvd_of_dvd_mul_left (by rw[←z];exact dvd_mul_left _ _)
 obtain ⟨r,hr⟩:=dvd
 refine ⟨ha,r,?_,hr.trans (mul_comm _ _)⟩
 apply mul_right_cancel₀ rn
 rw[z,hr]
 ring
theorem u3m (e:u.umI A R a i):
 (udl.O1 u a).natDegree≤(p.r u.z).natDegree∧
 (p.r u.z).natDegree≤(udl.O1 u a).natDegree+(R i).natDegree:=by
 obtain ⟨ha,d,na,ra⟩:=e
 have n:=(u.good _ ha).rn
 have m:d*R i≠0:=ra ▸ n
 have gc:udl.O1 u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:udl.O1 u a≠0:=by rintro h;rw[h,zero_dvd_iff] at gc;exact n gc
 have dvd:d∣udl.O1 u a:=EuclideanDomain.dvd_gcd ⟨_,ra⟩ ⟨_,na⟩
 rw[u.oY a ha]
 refine ⟨natDegree_le_of_dvd gc n,?_⟩
 rw[ra,natDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)]
 exact Nat.add_le_add_right (natDegree_le_of_dvd dvd dn) _
theorem u4O (D:Mt) (ad:u.Asm B g a) (e:u.umI A R a i):
 uff D (u.ASr a) (u.denom a) v.t⊆uff D (A i) (R i*v.t) v.t:=by
 obtain ⟨_,d,na,ra⟩:=e
 intro k hk
 obtain ⟨m,w,h⟩:=Finset.mem_filter.mp hk
 have n:=usH (ad.sn.of_isCoprime_of_dvd_left (show d∣p.r a from ⟨_,ra⟩)) k
 refine Finset.mem_filter.mpr ⟨m,w,?_⟩
 rw[denom,na,ra,mul_assoc,eval_mul,eval_mul] at h
 apply mul_left_cancel₀ n
 rw[h]
 ring
def ucJ (g:Model Kc Kl q):=Finset.univ.filter fun i=>g.k i=0
theorem umG {a:K} {P:K[X]} {A:Finset I} (d:yK g a P A):
 (ucJ g).card=d.D.n0:=by unfold Mt.n0;rw[d.orders];rfl
--AG_BIN6_DUPFACTOR_77
private abbrev K2 (x:Pin f w g P Az) (u:v.Equiv w) (H:Finset K) (A R:K→K[X]) (U G:K[X]) (s:ℕ):=
  udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (AKg v u.z) s
private abbrev K3 (x:Pin f w g P Az) (u:v.Equiv w) (H:Finset K) (A R:K→K[X]) (U G:K[X]):=
  AOj H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (AKg v u.z) (ucJ g)
private abbrev K4 (x:Pin f w g P Az) (u:v.Equiv w) (M:Finset L) (H:Finset K) (A R:K→K[X]) (U G:K[X]):=
  CMA M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G
private theorem K8 (d:yK g u.z (P u.z) (Az u.z)) {a:K}:
    udl.mass g Az a≤d.D.n0:=by
  rw[←umG d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
private theorem K7 {x:Pin f w g P Az} {a i:K} {N:ℕ} (ad:u.Asm B g a) (e:u.umI A R a i)
    (SP:N≤((uff (x.d u.z u.hz.mem).D (u.ASr a) (u.denom a) v.t)\ucJ g).card+udl.mass g Az a+YX (x.d u.z u.hz.mem).D v.t):
    N≤((uff (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t)\ucJ g).card+udl.mass g Az a+YX (x.d u.z u.hz.mem).D v.t:=
  SP.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
    (Finset.sdiff_subset_sdiff (u.u4O _ ad e) (Finset.Subset.refl _))) _) _)
theorem Mpm (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkv (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.HZR M∧5*(b.Dbg M).W<b.APv M i+5*(11150*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.IEj ground graph (x.AHN u.z u.hz.mem) KX (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpo (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkx (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H93 M∧5*(b.Dap M).W<b.u8b M i+5*(10000*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Siw ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpp (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fky (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H94 M∧5*(b.Daq M).W<b.u8c M i+5*(9150*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Siy ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpq (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkz (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H95 M∧5*(b.Dar M).W<b.u8d M i+5*(8334*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Siz ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpt (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk2 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H98 M∧5*(b.Dau M).W<b.u8g M i+5*(10100*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+1200*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Si2 ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem LSf (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkI (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.HXh M∧5*(b.DZb M).W<b.FIK M i+5*(10150*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2000*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Ovr ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem LSg (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkJ (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.HXi M∧5*(b.DZc M).W<b.FIL M i+5*(12134*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+320*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Ovs ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem LSh (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkK (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.HXj M∧5*(b.DZd M).W<b.FIM M i+5*(11338*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+240*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Ovt ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem LSi (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkL (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.HXk M∧5*(b.DZe M).W<b.FIN M i+5*(10500*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2000*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Ovu ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mps (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk1 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H97 M∧5*(b.Dat M).W<b.u8f M i+5*(8480*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Si1 ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpr (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk0 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H96 M∧5*(b.Das M).W<b.u8e M i+5*(10328*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Si0 ground graph (x.AHN u.z u.hz.mem) KX (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
theorem Mpn (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkw (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (ha:a∈W) (hi:i∈H) (e:u.umI A R a i)
 (no:¬udl.AZl u x U (AKg v u.z) a):
 b.H92 M∧5*(b.DPv M).W<b.APv M i+5*(10000*udl.mass g Az a+
  20000*YX (x.d u.z u.hz.mem).D v.t+2790*(udl.O1 u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.u3m e
 refine b.Siv ground graph (x.AHN u.z u.hz.mem) KX (umG d) hi _ _ ?_ kg deg ?_ no
 ·exact K8 u d
 exact K7 u (all _ ha) e (u.uxw x hq ch all sz a ha)
end
section
theorem SkN (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (Qm:5000000000000000≤W.card)
 (pa:udK.ueG S 84 f.a) (KG:∀z∈S,ubx.ufs Kc Kl (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (KX:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z)):
 ∃E⊆W,W.card≤E.card+3340912621∧∃(H:Finset K) (A R:K→K[X]) (G:K[X]) (ρ:K→K),
 udI (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (AKg v u.z) (2401+2097152)∧
 ∀a∈E,ρ a∈H∧u.umI A R a (ρ a):=by
 have pick (t:RatK) (h:t∈W.image u.ARB):∃y∈W,u.ARB y=t:=Finset.mem_image.mp h
 choose! rep sr er using pick
 let ρ:=fun a=>rep (u.ARB a)
 let J:=W.image ρ
 have eq (a:K) (ha:a∈W):u.ARB (ρ a)=u.ARB a:=er _ (Finset.mem_image_of_mem _ ha)
 have sub:J⊆W:=by
  intro b hb
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact sr _ (Finset.mem_image_of_mem _ ha)
 have inj:Set.InjOn u.ARB J:=by
  intro b hb c hc h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hc
  rw[eq _ ha,eq _ hm] at h
  exact congrArg rep h
 have sz:6≤J.card:=by
  by_contra! small
  have se:W.image u.ARB⊆J.image u.ARB:=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ ha,eq _ ha⟩
  have k:=u.ImU (N:=5) x hq KG ch all
    ((Finset.card_le_card se).trans (Finset.card_image_le.trans (by omega)))
  omega
 have d:=u.HXO x hq ch (W:=J) (fun y hy=>all _ (sub hy)) sz inj hu ur hc
   (XC:=2401+2097152) (by
    intro y hy
    have h:=Finset.card_le_univ (u.DJk x y)
    rw[BinaryIRSProfile.card_index] at h
    omega)
 obtain ⟨σ,_⟩:=x.kM u.z u.hz.mem
 have tp:=u.Dtd x hq ch
 obtain ⟨H,sH,hH,A,R,G,graph,expr,_⟩:=M1i (x.AHN u.z u.hz.mem) tp
   (fun n=>uhr.JsB σ n (u.Dbs x hq ch.rt) tp (x.AHN u.z u.hz.mem)
     (u.uw8 x hq ch.rt pa tp)) d (fun _ _ _ _ ne=>u.Haf hq ch ne)
 let E:=W.filter fun a=>ρ a∈H
 have sE:E⊆W:=Finset.filter_subset _ _
 have AUr:(W\E).image u.ARB⊆(J\H).image u.ARB:=by
  intro t ht
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_image.mpr ⟨ρ a,Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem ρ m,fun h=>n (Finset.mem_filter.mpr ⟨m,h⟩)⟩,eq _ m⟩
 have Kw:((W\E).image u.ARB).card≤29816:=by
  apply (Finset.card_le_card AUr).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  have:=KX.AoU.1
  omega
 have few:=u.ImU x hq KG ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) Kw
 rw[Finset.card_sdiff_of_subset sE] at few
 refine ⟨E,sE,by omega,H,A,R,G,ρ,graph,?_⟩
 intro a ha
 obtain ⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact ⟨h,u.S11 (all _ ma).mem (all _ (sub (sH h))).mem
   (eq a ma).symm (graph.WU _ h) (expr _ h)⟩
end
section
private theorem K5 (d:yK g u.z (P u.z) (Az u.z)):
    Disjoint (ucJ g) (ugf d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
private theorem K9 {x:Pin f w g P Az} {s:ℕ}
    (hq:q=1∨q=2) (sz:6≤W.card)
    (graph:K2 x u H A R U G s) (b:K3 x u H A R U G)
    {f₁ f₂:Option L→List L→ L[X]} {a:K} (ha:a∈E) (ad:u.Asm B g a) (hi:ρ a∈H) (ex:u.umI A R a (ρ a))
    (BTl:∀a∈E,b.Jss f₁ f₂ M (ρ a) (μ (a^q)) ((w.P a).map μ))
    (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a):
    b.CCu f₁ f₂ Kc Kl M (ρ a) (μ (a^q)) ((w.P a).map μ) ((Az a).filter fun i=>g.k i=0):=by
  let d:=x.d u.z u.hz.mem
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆ucJ g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  refine ⟨BTl a ha,st,?_,?_⟩
  ·intro i h
   refine ⟨?_,u.u4W x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
   rw[d.orders];exact (Finset.mem_filter.mp h).2
  intro i h
  apply u14
  apply u.uuh x ad.mem
  rcases Finset.mem_union.mp h with l|l
  ·exact (Finset.mem_filter.mp l).1
  exact u.u5X x hq ad sz i l
private theorem K6 {x:Pin f w g P Az} {s:ℕ}
    (graph:K2 x u H A R U G s) {Q:I→Prop}
    (h1:∀i,i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=1∧v.t.eval (BinaryIRSProfile.domain j)=0)→Q i)
    (h2:∀i,i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=2)→Q i)
    (h3:∀i,i∈Finset.univ.filter (fun j=>(x.d u.z u.hz.mem).D.k j=3)→v.t.eval (BinaryIRSProfile.domain i)≠0→Q i)
    (i:I) (h0:i∉ucJ g) (h1':i∉ugf (x.d u.z u.hz.mem).D v.t):Q i:=by
  let d:=x.d u.z u.hz.mem
  have Abb:d.D.k i≤3:=x.US u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
     by_contra htn;exact h1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   exact h1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩)
  by_cases hk2:d.D.k i=2
  ·exact h2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩)
  have hk3:d.D.k i=3:=by omega
  exact h3 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) (graph.clear i (by change 2≤d.D.k i;omega))
theorem RpG (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkv (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.HZR M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Dbg M) rfl
 let p₀:=b.usy f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Dbg M).T p₀+Fintype.card (BQh N.m N.Kw (b.Dbg M).w)<Fintype.card (Col (b.Dbg M)):=
   b.utq ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Dbg M).T<Fintype.card K:=by
  change q*362279250<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Dbg M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Dbg M) rfl ad
  refine b.S1e ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpm x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.Cqk hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SL7 f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMF ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 14100≤20000 by decide).trans (Ya _ _ _ _ (b.SLi f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SMV ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 14100≤20000 by decide).trans (Ya _ _ _ _ (b.SMN ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpI (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkx (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H93 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Dap M) rfl
 let p₀:=b.us0 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Dap M).T p₀+Fintype.card (BQh N.m N.Kw (b.Dap M).w)<Fintype.card (Col (b.Dap M)):=
   b.SAW ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Dap M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Dap M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Dap M) rfl ad
  refine b.S1g ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpo x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2v hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SL9 f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMH ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12950≤20000 by decide).trans (Ya _ _ _ _ (b.SLk f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLc ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12950≤18850 by decide).trans (Ya _ _ _ _ (b.SMP ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpJ (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fky (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H94 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Daq M) rfl
 let p₀:=b.us1 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Daq M).T p₀+Fintype.card (BQh N.m N.Kw (b.Daq M).w)<Fintype.card (Col (b.Daq M)):=
   b.SAX ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Daq M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Daq M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Daq M) rfl ad
  refine b.S1h ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpp x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2w hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SMA f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMI ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12100≤20000 by decide).trans (Ya _ _ _ _ (b.SLl f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLd ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12100≤18000 by decide).trans (Ya _ _ _ _ (b.SMQ ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpK (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkz (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H95 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Dar M) rfl
 let p₀:=b.us2 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Dar M).T p₀+Fintype.card (BQh N.m N.Kw (b.Dar M).w)<Fintype.card (Col (b.Dar M)):=
   b.SAY ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Dar M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Dar M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Dar M) rfl ad
  refine b.S1i ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpq x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2x hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SMB f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMJ ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 11284≤20000 by decide).trans (Ya _ _ _ _ (b.SMX f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLe ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 11284≤17184 by decide).trans (Ya _ _ _ _ (b.SMR ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem Roa (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk2 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H98 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.M4b hq (b.Dau M) rfl
 let p₀:=b.us5 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Dau M).T p₀+Fintype.card (BQh N.m N.Kw (b.Dau M).w)<Fintype.card (Col (b.Dau M)):=
   b.SAb ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Dau M).T<Fintype.card K:=by
  change q*380000000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Dau M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.SlJ hq (b.Dau M) rfl ad
  refine b.S1l ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpt x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O20 hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SME f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMM ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 11608≤20000 by decide).trans (Ya _ _ _ _ (b.SMa f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLh ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 11608≤17508 by decide).trans (Ya _ _ _ _ (b.SMU ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem Oup (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkI (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.HXh M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.LSw hq (b.DZb M) rfl
 let p₀:=b.C6z f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.DZb M).T p₀+Fintype.card (BQh N.m N.Kw (b.DZb M).w)<Fintype.card (Col (b.DZb M)):=
   b.OvB ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.DZb M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.DZb M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.Ov3 hq (b.DZb M) rfl ad
  refine b.OwL ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.LSf x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.Ojc hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.OvT f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.OvX ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12100≤20000 by decide).trans (Ya _ _ _ _ (b.Ovf f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.OvP ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12100≤18000 by decide).trans (Ya _ _ _ _ (b.Ovb ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem Ouq (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkJ (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.HXi M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.LSx hq (b.DZc M) rfl
 let p₀:=b.C60 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.DZc M).T p₀+Fintype.card (BQh N.m N.Kw (b.DZc M).w)<Fintype.card (Col (b.DZc M)):=
   b.OvC ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.DZc M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.DZc M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.Ov4 hq (b.DZc M) rfl ad
  refine b.OwM ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.LSg x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.Ojd hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.OvU f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.OvY ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12950≤20000 by decide).trans (Ya _ _ _ _ (b.Ovg f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.OvQ ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12950≤18850 by decide).trans (Ya _ _ _ _ (b.Ovc ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem Our (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkK (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.HXj M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.LSy hq (b.DZd M) rfl
 let p₀:=b.C61 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.DZd M).T p₀+Fintype.card (BQh N.m N.Kw (b.DZd M).w)<Fintype.card (Col (b.DZd M)):=
   b.OvD ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.DZd M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.DZd M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.Ov5 hq (b.DZd M) rfl ad
  refine b.OwN ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.LSh x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.Oje hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.OvV f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.OvZ ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12100≤20000 by decide).trans (Ya _ _ _ _ (b.Ovh f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.OvR ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12100≤18000 by decide).trans (Ya _ _ _ _ (b.Ovd ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem Ous (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:FkL (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.HXk M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.LSz hq (b.DZe M) rfl
 let p₀:=b.C62 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.DZe M).T p₀+Fintype.card (BQh N.m N.Kw (b.DZe M).w)<Fintype.card (Col (b.DZe M)):=
   b.OvE ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.DZe M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.DZe M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.Ov6 hq (b.DZe M) rfl ad
  refine b.OwO ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.LSi x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.Ojf hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.OvW f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.Ova ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 12450≤20000 by decide).trans (Ya _ _ _ _ (b.Ovi f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.OvS ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 12450≤18350 by decide).trans (Ya _ _ _ _ (b.Ove ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpM (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk1 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H97 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Dat M) rfl
 let p₀:=b.us4 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Dat M).T p₀+Fintype.card (BQh N.m N.Kw (b.Dat M).w)<Fintype.card (Col (b.Dat M)):=
   b.SAa ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Dat M).T<Fintype.card K:=by
  change q*381586166<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Dat M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Dat M) rfl ad
  refine b.S1k ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mps x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2z hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SMD f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SML ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 11430≤20000 by decide).trans (Ya _ _ _ _ (b.SMZ f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLg ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 11430≤17330 by decide).trans (Ya _ _ _ _ (b.SMT ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpL (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fk0 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H96 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.Das M) rfl
 let p₀:=b.us3 f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.Das M).T p₀+Fintype.card (BQh N.m N.Kw (b.Das M).w)<Fintype.card (Col (b.Das M)):=
   b.SAZ ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.Das M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.Das M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.Das M) rfl ad
  refine b.S1j ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpr x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2y hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SMC f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMK ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 13278≤20000 by decide).trans (Ya _ _ _ _ (b.SMY f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SLf ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 13278≤19178 by decide).trans (Ya _ _ _ _ (b.SMS ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
theorem RpH (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y) (sz:6≤W.card)
 (KX:Fkw (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 {s:ℕ} (graph:K2 x u H A R U G s) (b:K3 x u H A R U G) (ground:K4 x u M H A R U G)
 (real:∀a∈E,ρ a∈H∧u.umI A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a)
 (AhT:∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)
 (clear:∀a∈E,∀i∈ucJ g,¬u.uzi x i a)
 (vK:b.H92 M) (Qm:1000000000≤E.card):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,BTl⟩:=u.u5D x hq ch all sz b real AhT
 let N:=u.u5T hq (b.DPv M) rfl
 let p₀:=b.usz f₁ f₂ Kc Kl M
 have A4H:ug2.BF4 (b.DPv M).T p₀+Fintype.card (BQh N.m N.Kw (b.DPv M).w)<Fintype.card (Col (b.DPv M)):=
   b.SAU ground f₁ f₂ Kc Kl graph.clear (x.US u.z u.hz.mem) (umG d) vK
 have size:q*(b.DPv M).T<Fintype.card K:=by
  dsimp only[DPv,ug2.u6h]
  have:=Finset.card_le_univ E
  omega
 have UZ (c:Col (b.DPv M)→L) (ok:BG6 p₀ c) (Acf:ug2.Acf c N.matrix) (a:K) (ha:a∈E):
   BfJ c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  have ck:=K9 u hq sz graph b ha ad hi ex BTl clear
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨MG,cu,cv,O1⟩:=u.u8q hq (b.DPv M) rfl ad
  refine b.S1f ground f₁ f₂ Kc Kl N rfl ck ok Acf ((udl.O1 u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) MG cu cv O1
   (fun o ho=>u.u5F a o (AhT a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.Mpn x hq ch all sz KX graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,Ya⟩:=ug2.gate p₀ N q (by omega) A4H size E P UZ
 have AYr:=K5 u d
 refine b.O2t hq vK (ucJ g) (umG d) AYr n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact Ya _ _ _ _ (b.SL8 f₁ f₂ Kc Kl i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.SMG ground f₁ f₂ Kc Kl
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (Ya _ _ _ _ hj)
 ·exact K6 u graph
   (fun i hi=>(show 14100≤20000 by decide).trans (Ya _ _ _ _ (b.SLj f₁ f₂ Kc Kl i hi)))
   (fun i hi=>Ya _ _ _ _ (b.SMW ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i hi))
   (fun i hi htn=>(show 14100≤20000 by decide).trans (Ya _ _ _ _ (b.SMO ground f₁ f₂ Kc Kl (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i hi htn)))
end
section
theorem Rtp (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:A0K u g B)
 (all:∀y∈W,u.Asm B g y)
 (pa:udK.ueG S 84 f.a) (KG:∀z∈S,ubx.ufs Kc Kl (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (KX:upa (x.d u.z u.hz.mem).D (p.r u.z) v.t U (AKg v u.z))
 (no:∀a∈W,¬udl.AZl u x U (AKg v u.z) a):
 ∃E⊆W,W.card≤E.card+5000000000000000∧AFe Kc Kl q E P Az (4580000000000000000*q):=by
 by_cases Qm:5000000000000000≤W.card
 case neg=>exact ⟨W,Finset.Subset.refl _,by omega,uwE (by omega)⟩
 have sz:6≤W.card:=by omega
 obtain ⟨T,sub,szT,H,A,R,G,ρ,graph,real⟩:=u.SkN x hq ch all Qm pa KG hu ur hc KX
 let d:=x.d u.z u.hz.mem
 have ct:=x.AHN u.z u.hz.mem
 obtain ⟨ha,hb⟩:=u.LqA x ch
 have lim:=KX.AoU.1
 have few:=KX.AoU.2
 obtain ⟨b⟩:=graph.FpB ct (x.US u.z u.hz.mem)
   (udI.Jow ct (by omega) ha hb) (ucJ g)
   (by intro i hi;rw[d.orders];exact (Finset.mem_filter.mp hi).2)
 obtain ⟨M,ground⟩:=udI.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
  (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
 obtain ⟨a,h⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 have ready:(b.uks M).card≤200000000∧∀E:Finset K,E⊆T→
    (∀a∈E,∀o∈b.uks M,ALf o (p.r a)≠0)→
    (∀a∈E,∀i∈ucJ g,¬u.uzi x i a)→1000000000≤E.card→
    AFe Kc Kl q E P Az (4580000000000000000*q):=by
  rcases KX.uDdK graph.tn (ugW.Rjm ct (u.Dtd x hq ch)) with ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac|ac
  ·have vK:=(u.Mpm x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rg4 M vK,fun E sE AhT clear bigE=>
     u.RpG x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpo x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhu M vK,fun E sE AhT clear bigE=>
     u.RpI x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpn x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rg5 M vK,fun E sE AhT clear bigE=>
     u.RpH x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpp x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhv M vK,fun E sE AhT clear bigE=>
     u.RpJ x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpq x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhw M vK,fun E sE AhT clear bigE=>
     u.RpK x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpr x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhx M vK,fun E sE AhT clear bigE=>
     u.RpL x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mps x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhy M vK,fun E sE AhT clear bigE=>
     u.RpM x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.Mpt x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Rhz M vK,fun E sE AhT clear bigE=>
     u.Roa x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.LSf x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Oua M vK,fun E sE AhT clear bigE=>
     u.Oup x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.LSg x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Oub M vK,fun E sE AhT clear bigE=>
     u.Ouq x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.LSh x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Ouc M vK,fun E sE AhT clear bigE=>
     u.Our x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
  ·have vK:=(u.LSi x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.Oud M vK,fun E sE AhT clear bigE=>
     u.Ous x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no AhT clear vK bigE⟩
 obtain ⟨small,finish⟩:=ready
 obtain ⟨F,hF,free⟩:=u.S7j x hq ch
 obtain ⟨J,hJ,clear⟩:=Sfv p hq (b.uks M)
 let E:=T\(F∪J)
 have DJk:T.card≤E.card+(F∪J).card:=by
  have:=Finset.card_le_card (show T⊆E∪(F∪J) by
   intro a ha
   by_cases h:a∈F∪J
   ·exact Finset.mem_union_right _ h
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  exact this.trans (Finset.card_union_le _ _)
 have both:=Finset.card_union_le F J
 have sE:E⊆T:=Finset.sdiff_subset
 refine ⟨E,sE.trans sub,by omega,?_⟩
 refine finish E sE ?_ ?_ (by omega)
 ·intro a ha
  exact clear a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h))
 intro a ha
 exact free a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h))
end
end vP.AAA.Reduced.Equiv
namespace vP.AAA.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K→K[X]} {U V:K[X]} {W:Finset K}
theorem SGx {y:K} (hy:y∈u.V):
  (udl.O1 u y).natDegree≤(p.r u.z).natDegree:=by
 rw[u.oY y hy]
 exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ hy).rn
private theorem Lq {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1300*(2*(n:ℤ)+(m:ℤ))≤318958000+1197*(v:ℤ))
 (few:n+m≤20272) (AYb:n+m+v≤24100) (XC:j≤t)
 (budget:150*r+220*t+90*n+183*i≤1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2401+n+j)):=by
 left
 refine ⟨by omega,?_⟩
 have width:220*(3*(r+t+i)+2*(2401+n+j))≤9256440:=by omega
 clear budget XC
 omega
theorem Scy (X7:G1M) (L8:vP.AAA.JiP)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ANY g) (ch:A0K u g B)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (all:∀y∈W,u.Asm B g y) (sz:6≤W.card) (side:Lcs x p B)
  (pa:udK.ueG S 84 f.a) (KG:∀z∈S,ubx.ufs Kc Kl (Az z)):
  ∃E⊆W,AFe Kc Kl q E P Az (4580000000000000000*q)∧
   ∃A⊆W\E,W.card≤A.card+E.card+1335000000000000000∧
    (A.image u.ARB).card≤90000010000:=by
 obtain ⟨U,V,hu,ur0,hc⟩:=C6L (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨m,sp,bt⟩:=side.2 y a.good
 have b:CW8 w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have c:IsCoprime (p.r u.z) (p.DUb y m):=bt ▸ a.rb
 have flat:p.d y u.z=0:=by
  unfold vP.AAA.d
  rw[mul_comm]
  exact u.flat y a.mem
 have H:=uez.FpN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 have degree:=natDegree_le_of_dvd (u.u9C x ch (all y hy) hu ur0) u.hz.rn
 have led:=L8 b t u.hz sp flat c (u.Dtd x hq ch) ch.rt hu hc ur degree _ H
 let M:=W.filter (udl.AZl u x U (AKg v u.z))
 have sm:M⊆W:=Finset.filter_subset _ _
 have MO:∀z∈M,udl.AZl u x U (AKg v u.z) z:=fun y h=>(Finset.mem_filter.mp h).2
 have no:∀z∈W\M,¬udl.AZl u x U (AKg v u.z) z:=by
  intro z hz e
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp hz
  exact n (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain ⟨E,CJj,sizeE,KX⟩:=u.Rtp x hq ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1)
   pa KG hu ur hc led no
 have L5:M⊆W\E:=by
  intro z h
  exact Finset.mem_sdiff.mpr ⟨sm h,fun e=>(Finset.mem_sdiff.mp (CJj e)).2 h⟩
 rw[Finset.card_sdiff_of_subset sm] at sizeE
 have aw:∀z∈M,u.Asm B g z:=fun _ h=>all _ (sm h)
 have diag:let D:=(x.d u.z u.hz.mem).D
   uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+AKg v u.z)+2*(2401+D.n0+YX D v.t)):=by
  have small:=t.1.uu3.2.1
  have few:=t.1.area77x9
  have AwU:=ulf (x.d u.z u.hz.mem).D (u.Dtd x hq ch).tn
  have vK:=led.AoU.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=t.1
  exact Lq short small few AwU vK
 have Ls:(x.d u.z u.hz.mem).D.n0+(x.d u.z u.hz.mem).D.n1+
    (x.d u.z u.hz.mem).D.n3≤42000:=by
  have small:=t.1.uu3.2.1
  have few:=t.1.area77x9
  omega
 have first:∀Lw⊆M,Set.InjOn u.ARB Lw→Lw.card≤210900000000000000:=by
  intro Lw sub inj
  by_cases Qm:6≤Lw.card
  ·exact (u.Myy x hq ch pa (fun _ h=>aw _ (sub h)) Qm inj hu ur hc (by have:=led.AoU.1;omega) diag
    (by
     have small:=t.1.uu3.2.1
     have few:=t.1.area77x9
     dsimp only
     intro l c _ hi
     clear * - small few hi
     omega)
    515 (by decide) (by
     have small:=t.1.uu3.2.1
     have few:=t.1.area77x9
     dsimp only; clear * - small few;omega)
    (fun _ h=>MO _ (sub h))).trans (by
     unfold Av6
     rw[if_pos Ls]
     decide)
  omega
 obtain ⟨A,sa,sn,im,_⟩:=Mu8 0 (by decide) X7 x hq u ch M aw KG (fun y h=>BIm y (sm h)) first
 exact ⟨E,CJj.trans Finset.sdiff_subset,KX,A,sa.trans L5,by omega,im⟩
private theorem MT {α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α) (tag:α→β) (O1 mass:α→ℕ) (bound:∀y∈W,mass y≤12937):
  ∃U⊆W,(∀y∈U,IA4 W tag O1 mass (mass y) (O1 y))∧
     ((W\U).image tag).card≤106000000000000:=by
 let U:=W.filter fun y=>IA4 W tag O1 mass (mass y) (O1 y)
 refine ⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let H (i:ℕ):=(W\U).filter fun y=>mass y/11=i
 have small (i:ℕ) (hi:i∈Finset.range 1177):((H i).image tag).card≤90000010000:=by
  by_contra! hm
  obtain ⟨y,hy,le⟩:=Finset.exists_min_image (H i) O1
   (Finset.card_pos.mp (lt_of_lt_of_le (lt_trans (by decide) hm) Finset.card_image_le))
  obtain ⟨hy,eq⟩:=Finset.mem_filter.mp hy
  obtain ⟨hw,nu⟩:=Finset.mem_sdiff.mp hy
  apply nu
  refine Finset.mem_filter.mpr ⟨hw,H i,(Finset.filter_subset _ _).trans Finset.sdiff_subset,hm,le,?_⟩
  intro z hz
  have he:mass z/11=i:=(Finset.mem_filter.mp hz).2
  omega
 have sub:(W\U).image tag⊆(Finset.range 1177).biUnion fun i=>(H i).image tag:=by
  intro v hv
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
  have:=bound y (Finset.mem_sdiff.mp hy).1
  exact Finset.mem_biUnion.mpr ⟨mass y/11,Finset.mem_range.mpr (by omega),
   Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,rfl⟩)⟩
 have up:=Finset.sum_le_sum small
 rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at up
 exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (up.trans (by decide)))
private theorem MM {α β:Type} [DecidableEq α] [DecidableEq β]
  {M R:Finset α} {tag:α→β} (small:(R.image tag).card≤106000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤215500000000000000):
  ∀A⊆M∪R,Set.InjOn tag A→A.card≤215606000000000000:=by
 intro A sub inj
 have h:=first (A∩M) Finset.inter_subset_right
  (fun _ hx _ hy=>inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
 have rs:A\M⊆R:=by
  intro y hy
  obtain ⟨ay,my⟩:=Finset.mem_sdiff.mp hy
  exact (Finset.mem_union.mp (sub ay)).resolve_left my
 have ir:Set.InjOn tag ↑(A\M):=fun _ hx _ hy=>inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
 have b:(A\M).card≤106000000000000:=by
  rw[←Finset.card_image_of_injOn ir]
  exact (Finset.card_le_card (Finset.image_mono tag rs)).trans small
 have:=Finset.card_inter_add_card_sdiff A M
 omega
private theorem MN {α β:Type} [DecidableEq α] [DecidableEq β]
  {M E U W:Finset α} {tag:α→β} (incl:U⊆W) (M8:E⊆U) (LP:M⊆U\E)
  (size:U.card≤M.card+E.card+200000000000)
  (small:((W\U).image tag).card≤106000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤215500000000000000):
  ∃joined⊆W\E,W.card≤joined.card+E.card+200000000000∧
   ∀A⊆joined,Set.InjOn tag A→A.card≤215606000000000000:=by
 refine ⟨M∪(W\U),?_,?_,MM small first⟩
 ·intro y hy
  rcases Finset.mem_union.mp hy with a|a
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp (LP a)
   exact Finset.mem_sdiff.mpr ⟨incl b,c⟩
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp a
   exact Finset.mem_sdiff.mpr ⟨b,fun e=>c (M8 e)⟩
 ·have dis:Disjoint M (W\U):=Finset.disjoint_left.mpr fun _ a b=>
   (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp (LP a)).1
  rw[Finset.card_union_of_disjoint dis]
  have:=Finset.card_sdiff_add_card_eq_card incl
  omega
theorem Scx (X7:G1M)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ANY g) (ch:A0K u g B)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (all:∀y∈W,u.Asm B g y) (sz:6≤W.card) (side:JiF x p B)
  (pa:udK.ueG S 84 f.a) (KG:∀z∈S,ubx.ufs Kc Kl (Az z)):
  ∃E⊆W,AFe Kc Kl q E P Az (4580000000000000000*q)∧
   ∃A⊆W\E,(W.card≤A.card+E.card+1336000000000000000∨W.card≤E.card+1339420000000000000)∧
    (A.image u.ARB).card≤90000010000:=by
 by_cases many:90000010000<(W.image u.ARB).card
 case neg=>
  refine ⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
  exact ⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
 obtain ⟨U,V,hu,ur0,hc⟩:=C6L (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 have wh:g.WF≤5618604:=by
  obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u9C x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain ⟨sm,lo,Fm7,diag,AQr,led⟩:=u.Rhn x hq ch all sz wh side pa hu ur hc BIm
 let d:=x.d u.z u.hz.mem
 have Kw:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.US u.z u.hz.mem i
 have bound (y:K) (_:y∈W):udl.mass g Az y≤12937:=by
  apply ((udl.DaG (g:=g) (y:=y) Az).trans (ucg.ueQ d Kw).1.ge).trans
  exact (Nat.le_add_right _ _).trans lo
 obtain ⟨Low,lowSub,lowCut,small⟩:=MT W u.ARB (fun y=>(udl.O1 u y).natDegree)
  (udl.mass g Az) bound
 obtain ⟨E,CJj,M,L5,ms,KX,MO⟩:=udl.Sxc u x led hq win wh
  (fun y h=>⟨u.SGx (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>BIm y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl lowSub
 have mW:M⊆W:=L5.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.ARB Lw→Lw.card≤215500000000000000:=by
  intro Lw sub inj
  by_cases Qm:6≤Lw.card
  ·exact (u.Myy x hq ch pa (fun _ h=>all _ (mW (sub h))) Qm inj hu ur hc
      Fm7 diag AQr 504 (by decide) (fun _=>le_rfl) (fun _ h=>MO _ (sub h))).trans
      (by unfold Av6;split_ifs<;>decide)
  omega
 obtain ⟨joined,sy,ny,iy⟩:=MN lowSub CJj L5 ms small first
 have yW:joined⊆W:=sy.trans Finset.sdiff_subset
 obtain ⟨A,sa,sn,im,peel⟩:=Mu8 4706000000000000 (by decide) X7 x hq u ch joined (fun _ h=>all _ (yW h)) KG (fun y h=>BIm y (yW h)) iy
 exact ⟨E,CJj.trans lowSub,KX,A,sa.trans sy,by omega,im⟩
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthPrSelect48

section UnitGroupOfFourthPrMain47
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open uby (Px)
open ucD.uc3 (upa)
set_option maxHeartbeats 2000000
open ub2 ub2.Wz ub2.Wz.vP.AAA.Reduced.uez
theorem Mrl [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (MG tP U:K[X]) (cn:MG≠0) (tn:tP≠0) (un:U≠0)
  (input:AaX A r)
  (low:D.n0+D.n1≤20272)
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤318958000+1197*(D.n3:ℤ))
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤322680000+1145*(D.n3:ℤ))
  (Lx:(Ayu (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)∧(((AZj (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)∨T60.u9Z A B r)∧¬T60.uoJ A B r)∨T60.uoJ A B r)))
  (AIb:AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (KG:¬ujH D) (zero:A.Akq B=0) (AT3:∀data:A.AFC B r,um0 data MG (tP^2*U) tP)
  (degree:U.natDegree≤MG.natDegree)
  (ix sl:ℕ) (e:uj3 D ix) (si:sl≤ ix)
  (ht:(Px (D.gj 2)).natDegree+4*tP.natDegree≤(D.gj 2).natDegree)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤D.Mg)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.Mg)
  (hm:Mb (udG p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.Mg:ℤ)-5242874))
  (tail:1000000*((D.Mg:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((Px (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.sK D:ℤ)<295936000000)
  :
  upa D MG tP U ix:=by
 have no:¬ C5x (SV A B r)
   ((Px (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply KG
  unfold C5x A0H A0G uhL at obj
  simp only[SV] at obj
  unfold ujH
  rcases obj with ACX | AM1 | BNz
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at ACX ⊢
   linarith only[ACX]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at AM1 ⊢
   linarith only[AM1]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at BNz ⊢
   linarith only[BNz]
 obtain ⟨fit65,path69⟩:=Lx
 have AQr:uhL (SV A B r)
   ((Px (D.gj 2)).natDegree:ℚ)<293707:=
  lt_of_not_ge (fun g=>no (Or.inr (Or.inr g)))
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=G3z (A:=A) (B:=B) (r:=r)
 have D10:let x:=SV A B r
        1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Ac6
  simp only[SV]
  push_cast at c ⊢
  exact c
 have Bo9:let x:=SV A B r
        1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Rl
  simp only[SV]
  push_cast at c ⊢
  exact c
 have core:Baz (SV A B r) ((Px (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,D10,Bo9,AQr,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:A1i.tail51 (SV A B r)
   ((Px (D.gj 2)).natDegree:ℚ) (ucu.sK D):=by
  refine ⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[SV]
  push_cast at c ⊢
  exact c
 have mv:BfK (SV A B r) ((Px (D.gj 2)).natDegree:ℚ)
   (ucu.sK D) MG.natDegree tP.natDegree U.natDegree ix sl (ucD.uc3.ukt D MG tP U):=
  ⟨core,ta,SS1 e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[SV];exact_mod_cast ht,
   by simp only[SV];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[SV];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[SV];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity,by unfold ucD.uc3.ukt;exact_mod_cast Nat.le_add_left (U.natDegree+9*tP.natDegree) (B9K D MG tP U)⟩
 have APS:1000000*((D.Mg:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((Px (D.gj 2)).natDegree:ℤ)<283796000000:=by
  by_contra! h
  apply KG
  unfold ujH
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (ucu.sK D)
  linarith only[h,ee]
 have CMp:Price72 ((SV A B r) 1) ((SV A B r) 4)
   ((SV A B r) 5) ((SV A B r) 6)
   MG.natDegree tP.natDegree U.natDegree ix (ucD.uc3.ukt D MG tP U) (ubQ.ukG tP):=by
  rcases path69 with ⟨fitFull,nb⟩|hp
  ·obtain ⟨cor,extra⟩:=(M6N MG (tP^2*U) tP tn cn (mul_ne_zero (pow_ne_zero _ tn) un) AT3 input zero nb Ac6 Rl AIb (by by_contra h;exact KG (Jh6 A B r h))).resolve_left no
   rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
   push_cast at extra
   apply Price72.monoBack (back:=(ujD D MG (tP^2*U):ℚ)) (by
     apply Nat.cast_le.mpr
     unfold ucD.uc3.ukt B9K
     omega)
   have special73 (kM:T60.u9Z A B r):
       Price72 ((SV A B r) 1) ((SV A B r) 4)
        ((SV A B r) 5) ((SV A B r) 6)
        MG.natDegree tP.natDegree U.natDegree ix (ujD D MG (tP^2*U):ℚ) (ubQ.ukG tP):=by
    have Kj:=kM.2.2 MG (tP^2*U) tP tn cn (mul_ne_zero (pow_ne_zero _ tn) un) AT3
    dsimp only at Kj
    rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at Kj
    push_cast at Kj
    have free (d:A.AFC B r):um0 d 1 1 1:=by
     intro x m kind site pr
     left
     simp[KT]
    have ws:=kM.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
    dsimp only at ws
    simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
    have Lo:=mv.withCorrection cor (raw:=(ujD D MG (tP^2*U):ℚ)) (by positivity)
    exact M8J (HDM input zero) AIb (Imy (HDM input zero) AIb Lo.core.uii kM.1 kM.2.1 ws)
     Lo (by exact_mod_cast degree) (by positivity)
     (by exact_mod_cast (show ubQ.ukG tP≤50*tP.natDegree by unfold ubQ.ukG;omega))
     kM.1 kM.2.1 Kj
   rcases fitFull with fitFull|kM
   ·rcases extra with extra|kM
    ·exact SyG (x:=SV A B r) (Ov:=ubQ.ukG tP)
       (z:=((Px (D.gj 2)).natDegree:ℚ))
       (HDM input zero) AIb fitFull (by simp only[SV];exact_mod_cast low)
       (by simp only[SV];exact_mod_cast APS) (mv.withCorrection cor (by positivity)) (by exact_mod_cast degree) (by positivity) (by
         exact_mod_cast (show ubQ.ukG tP≤50*tP.natDegree by unfold ubQ.ukG;omega)) extra
    exact special73 kM
   exact special73 kM
  ·have KX:=hp MG (tP^2*U) tP tn cn (mul_ne_zero (pow_ne_zero _ tn) un) AT3
   rw[natDegree_mul (pow_ne_zero 2 tn) un,natDegree_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at KX
   apply Price72.Jib (by positivity)
   exact T60.CiH.X7 AIb fit65 mv (by exact_mod_cast degree) KX (by
     apply Nat.cast_le.mpr
     unfold ucD.uc3.ukt B9K
     omega)
 refine ⟨?_,?_,?_,?_,?_⟩
 ·simpa only [SV,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using CMp
 ·simpa only [SV] using fit65.Ay6
 ·simpa only [SV] using fit65.low
 ·simpa only [SV,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using fit65.range
 ·have hsz:=fit65.size
  simp only[SV,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at hsz
  have hle:((Px (D.gj 2)).natDegree:ℚ)+4*(ix:ℚ)+5242874≤D.Mg:=by
   exact_mod_cast (show (Px (D.gj 2)).natDegree+4*ix+5242874≤D.Mg by omega)
  linarith only[hsz,hle]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 900000
open ucD.uc3 (upa u9v)
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
open ucl ucl.u9d
local notation "L₀" => AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
private theorem LL (a b w i:ℕ)
  (ha:a+4*i+5242874≤w) (hb:b+2*i+2+5242874≤2097152+w):
  let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
  a+4*i+sl+5242874≤w∧b+2*i+sl+2+5242874≤2097152+w:=by
 dsimp only
 omega
open Reduced.uez
theorem Ccr.uCSJ [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] {s:Ra D} {wR:f.ARE}
  (b:Reduced.Equiv.CW8 wR y s) (h:uqd s) (g:p.AJK y)
  (a:p.Ccr z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.DUb z m))
  {tP U V:K[X]} (tp:uh7 D tP) (cp:IsCoprime (p.r y) tP)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (degree:U.natDegree≤(p.r y).natDegree)
  (ix:ℕ) (e:uj3 D ix)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤D.Mg)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.Mg)
  (tail:1000000*((D.Mg:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((Px (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.sK D:ℤ)<295936000000)
  :upa D (p.r y) tP U ix:=by
 obtain ⟨u,v,w,R,T,A,B,input,sh,tg,KG,zero,AIb,fit65,⟨data⟩⟩:=JpY h
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
 have AT3 (d:A.AFC B w):um0 d (p.r y) (tP^2*U) tP:=by
  apply a.uDhF b input d g flat c tp.tn cp hu cv du
  intro x h kind site pr hx
  exact tp.X7 d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
 obtain ⟨_,_,a0,b0,e0,_⟩:=tp.Au5
 have ht:=u7o (D:=D) (tP:=tP) ⟨a0,e0⟩
 let sl:=uhK D ix
 obtain ⟨la,lb⟩:=LL _ _ _ _ ha hb
 have det:=LRY input data ix sl la lb
 exact Mrl _ _ _ g.rn tp.tn un input (by have:=h.uu3.2.1;omega) sh tg fit65 AIb KG zero AT3
  degree ix sl e (min_le_left _ _) ht la lb det tail
theorem IDE [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH]:u9v:=by
 intro D s h
 obtain ⟨p,q,r,R,T,A,B,input,sh,tg,KG,zero,AIb,fit65,⟨data⟩⟩:=JpY h.1
 have AT3 (d:A.AFC B r):um0 d 1 (1^2*1) 1:=by
  intro x m kind site pr
  left
  simp[KT]
 have e:=(urt.IEH D).1
 obtain ⟨la,lb⟩:=LL _ _ _ 0 e.1 e.2.1
 have det:=LRY input data _ _ la lb
 have ht:=(u7o (D:=D) (tP:=1) (by simp))
 exact (Mrl _ _ _ one_ne_zero one_ne_zero one_ne_zero input
  (by have:=h.1.uu3.2.1;omega) sh tg fit65 AIb KG zero AT3
  le_rfl 0 _ e (min_le_left _ _) ht la lb det h.2).RA
end AAA
end vP
end
end Wz
end
section
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I→K} {g:Model Kc Kl q} {P:K→K[X]} {Az:K→Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced
open unc
variable {B:K→K[X]}
namespace Equiv
variable {U:Finset K}
open udK
private theorem Lg {k:ℕ} {u:K→K[X]} (h:ueG S k u):
  ueG S k (fun z=>hasseDeriv 2 (u z)):=by
 intro n
 obtain ⟨p,hp,e⟩:=h (n+2)
 refine ⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
 intro z hz
 simp only[hasseDeriv_coeff,eval_mul,eval_C,e z hz]
private noncomputable def L7 (κ a b c r s:K[X]):=
 op a κ (LY*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))
private theorem Mc {a b c r s:K→K[X]} (κ:K[X])
  (ha:ueG S 84 a) (hb:ueG S 84 b) (hc:ueG S 84 c)
  (hr:ueG S 84 r) (hs:ueG S 84 s):
  ueG S 588 (fun z=>L7 κ (a z) (b z) (c z) (r z) (s z)):=by
 have K0:=ueG.const (S:=S) κ
 have D0:=ueG.const (S:=S) LY
 have uq:=(ha.mul hb).deriv
 have l:=(ha.mul hr).add (hb.mul hs)
 have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
 exact (((ha.pow 2).mul (Lg w)).add
  (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
  ((((ha.mul (Lg ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)
private theorem MZ (σ:Ra D):
  (D.gj 2*D.gj 1).derivative*σ.R=
   (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 have a:=uk2 σ 1
 have b:=uk2 σ 2
 rw[derivative_mul] at a b ⊢
 unfold Mi
 linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)
private theorem Md (σ:Ra D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*L7 κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2)=
   ((D.gj 2*D.gj 1).derivative)^2*BMH σ κ:=by
 unfold L7 BMH
 rw[←ukk _ _ _ _ (uc9 _)
    (by rw[ulk,uif,zero_pow (by decide:2≠0)]),
   ←ukk _ _ _ _ (uc9 _)
    (by rw[ulk,ukK,zero_pow (by decide:2≠0)])]
 apply congrArg (op _ _)
 have he:=congrArg (fun x:K[X]=>x^2) (MZ σ)
 linear_combination -LY*(D.gj 1)*he
private noncomputable def L6 (g:Model Kc Kl q) (κ:K[X]) (t:K):=
 L7 κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
  (((g.F.coeff 1).coeff 2).map (evalRingHom t))
  (((g.F.coeff 1).coeff 0).map (evalRingHom t))
  (((g.F.coeff 0).coeff 2).map (evalRingHom t))
  (((g.F.coeff 0).coeff 4).map (evalRingHom t))
private theorem Ln {z:K} {V:K[X]} {A:Finset I} (d:yK g z V A)
  (σ:Ra d.D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*L6 g κ z=
   ((d.D.gj 2*d.D.gj 1).derivative)^2*BMH σ κ:=by
 have E:=Md σ κ
 rw[(u4g d 2).1,(u4g d 1).1,(u4g d 0).1,
  (u4g d 1).2,(u4g d 2).2] at E
 rw[(u4g d 2).1,(u4g d 1).1]
 exact E
theorem SyM (hq:q=1∨q=2) (win:ANY g) (many:1000≤U.card)
  (gs:∀y∈U,upe g P Az (@unx) y) (z:K):
  ¬ upe g P Az (@ui1) z:=by
 rintro ⟨d,σ,f,_⟩
 have Adi (y:K) (hy:y∈U):L6 g f.κ y=0:=by
  obtain ⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
  have H:=udK.Mvp sy f.κ f.mh R T inp.norm
  have e:=Ln dy sy f.κ
  rw[H,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (uiH sy))
 let T:=insert z U
 have par:ueG T 588 (L6 g f.κ):=
  Mc f.κ (F9M hq win 1 4 T) (F9M hq win 1 2 T)
   (F9M hq win 1 0 T) (F9M hq win 0 2 T) (F9M hq win 0 4 T)
 have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
 have ez:L6 g f.κ z=0:=pz.trans (Finset.sum_eq_zero fun y hy=>by rw[Adi y hy,mul_zero])
 have e:=Ln d σ f.κ
 rw[ez,mul_zero,←f.q2,f.oe] at e
 exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
  (mul_ne_zero (pow_ne_zero _ (udS _)) f.en) e.symm
end Equiv
end vP.AAA.Reduced
section
open vP.AAA.Reduced
theorem Mvr (X7:Equiv.G1M) (L8:vP.AAA.JiP)
  (hq:q=1∨q=2) (win:ANY g) (rate Kw:ℕ)
  (W:Finset K) (ZU:10000000000000000≤W.card)
  (BIm:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (KG:∀z∈W,ubx.ufs Kc Kl (Az z))
  (EqX:∃nn:ℕ,∀ z∈W,∀ d:yK g z (P z) (Az z),
   (uby.Px (d.D.gj 2)).natDegree=nn)
  (side:((∀z∈W,upe g P Az (@unx) z)∧
    rate=1700000000000000000∧Kw=5929000000000000000)∨
   ((∀z∈W,upe g P Az (@ui1) z)∧rate=280000000000000000∧Kw=5929000000000000000)):
  AFe Kc Kl q W P Az (Kw*q):=by
 obtain ⟨A,card,clean⟩:=N47.Jjm g win.lower win.A2j
 let T:=W \ A
 have t:T⊆W:=Finset.sdiff_subset
 have tc:W.card≤T.card+21000000000:=by
  have:=Finset.le_card_sdiff A W
  unfold T
  omega
 have lab:((∀z∈T,upe g P Az (@unx) z)∧rate=1700000000000000000)∨
   ((∀z∈T,upe g P Az (@ui1) z)∧rate=280000000000000000):=
  side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
 obtain ⟨f,AJO,Yw,l,w,x,al⟩:=Sdn hq win (Finset.card_pos.mp (by omega:0<T.card))
  (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2)
  (by obtain ⟨k,Q⟩:=EqX;exact ⟨k,fun z hz=>Q z (t hz)⟩) rate lab
 obtain ⟨nn,ASX⟩:=EqX
 have M9:∃den:ℕ,∀z∈T,(uby.Px (f.a z)).natDegree=den:=by
  refine ⟨nn,?_⟩
  intro z hz
  rw[x.a z hz]
  exact ASX z (t hz) (x.d z hz)
 have lin:=f.SGd AJO Yw l hq (by omega) M9
 obtain ⟨U,sub,k,XC,⟨j⟩⟩:=f.OjA hq (by omega) lin
 have hd:=AJO.restrict sub
 have wd:=Yw.restrict sub
 let a:=x.restrict sub
 obtain ⟨p⟩:=j.B5E hd (by omega)
 have pa:udK.ueG U 84 (f.restrict sub).a:=
  l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
 obtain ⟨u⟩:=p.OeO hd pa hq (by omega)
 obtain ⟨v⟩:=p.reduced
 obtain ⟨B,hb,EZv⟩:=B1G a p rate
  (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
 obtain ⟨r,ch⟩:=v.Ro1 _ wd hq u a pa B hb
 obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
 have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
 have ws:M⊆W:=(wu.trans sub).trans t
 have MG:W.card≤M.card+1000000000000:=by have:=r.XC;omega
 have KX {D F:Finset K} (sb:D⊆M)
   (e:F.card≤D.card+1336000000000000000+1000000000000∨F.card≤1349000000000000000)
   (ASZ:(D.image r.ARB).card≤90000010000):
   AFe Kc Kl q F P Az (1349000000000000000*q):=by
  have h:=r.ImU a hq (fun z hz=>KG z (t (sub hz))) ch (fun y hy=>ok y (sb hy)) ASZ
  apply uwE
  clear * - h e hq
  rcases hq with rfl|rfl<;>omega
 rcases EZv with ⟨gs,rg⟩|⟨az,ra⟩
 ·have bc:Kw=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6≤M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,CJj,pE,D,sb,skin,ASZ⟩:=r.Scy X7 L8 a hq win ch (fun z hz=>BIm z (ws hz)) ok sz gs pa (fun z hz=>KG z (t (sub hz)))
  have ew:E⊆W:=CJj.trans ws
  refine G1q ew pE (KX (sb.trans Finset.sdiff_subset) ?_ ASZ)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
 ·have bc:Kw=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4580000000000000000*q+1349000000000000000*q by omega]
  by_cases sz:6≤M.card
  case neg=>
   apply uwE
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,CJj,pE,D,sb,skin,ASZ⟩:=r.Scx X7 a hq win ch (fun z hz=>BIm z (ws hz)) ok sz az pa (fun z hz=>KG z (t (sub hz)))
  have ew:E⊆W:=CJj.trans ws
  refine G1q ew pE (KX (sb.trans Finset.sdiff_subset) ?_ ASZ)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
end
section
open vP.AAA.Reduced uc3
theorem MqA [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH]:vP.AAA.JiP:=by
 intro D S q f j p z y m s w b h g sp flat c tP U V tp cp hu cv du degree ix H
 exact sp.uCSJ b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem Rob [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH]:H9e:=by
 constructor
 ·intro Kc Kl q hq g win P Az V n gs
  exact Equiv.SyM hq win n gs
 refine ⟨uc3.SkR vP.AAA.IDE,?_⟩
 intro Kc Kl q hq g win S P Az _ BIm ⟨nn,ASX⟩ KG W sub ZU Kw side
 rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
 ·exact Mvr (@uc3.IB7 vP.AAA.IDE) MqA hq win
   1700000000000000000 5929000000000000000 W ZU (fun z hz=>BIm z (sub hz)) (fun z hz=>KG z (sub hz)) ⟨nn,fun z hz=>ASX z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
 ·exact Mvr (@uc3.IB7 vP.AAA.IDE) MqA hq win
   280000000000000000 5929000000000000000 W ZU (fun z hz=>BIm z (sub hz)) (fun z hz=>KG z (sub hz)) ⟨nn,fun z hz=>ASX z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
end
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitGroupOfFourthPrMain47

section UnitScalarTickets65
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ udR
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
variable {D:Mt}
set_option maxHeartbeats 2000000
open Wz
private theorem MP (FHo:u9v) {D:Mt} (ct:AYY D) (Kw:∀i,D.k i≤3) (rt:G1R D)
  (U:Finset K) (P:K→K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (AGy:∀y∈U,1479061≤((uff D (P y) 1 1)\C).card+(l+2401))
  (EH9:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card≤D.n0) (none:C.card=0) (nl:l=0):
  U.card≤8000000000000000:=by
 exact IB7 FHo ct Kw rt U P inj deg graph l C loC AGy EH9 sm _
   (JsS (by omega) (by omega) (by omega))

open udD (VJ)
open ubQ in
def Ms9:Prop:=
 ∀ {u:I→K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→K[X]) (Az:K→Finset I),
  5242874≤f.WF→(∀z y,ZG f.F z=ZG f.F y)→21000000000<U.card→
  (∀z∈U,VJ f.WF f.k (Az z)<82995)→
  (∀z∈U,∃d:yK f z (P z) (Az z),∃s:Ra d.D,
   (∀i,d.D.k i≤3)∧(unx s∨ui1 s))→
  (U.image P).card<8000000000000001
theorem SkS (FHo:u9v):Ms9:=by
 intro u g U P Az low oY many FJ7 AMp
 have Kw:g.WF≤5671550:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=AMp j hj
  have ar:CR6 d.D:=by
   rcases t with t|t
   ·exact CR6.g47 t.1 t.2
   exact CR6.ab47 t
  have ht:=ar.Kw
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.Jjm g low Kw
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=AMp z hz
 have ct:=N47.Jjj d (c z cz)
 have AwS (y:K) (hy:y∈U):
   (P y).natDegree≤1048575∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0)∧
   1479061≤((uff d.D (P y) 1 1)\(∅:Finset I)).card+2401:=by
  obtain ⟨e,_,_⟩:=AMp y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.AV0.trans ((oY z y).trans e.AV0.symm)
  refine ⟨e.D.Azg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold Mt.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold Mt.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.G1a e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.BSG i hi,e.Atw,d.Atw,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476660≤e.D.Az.card:=e.D.A5a
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have Gee:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=AMp y (sub hy)
  refine Jmp d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.ARs];exact e.D.A5a
  ·rw[d.weight,d.orders];exact FJ7 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.ARs] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.BSG i hi,e.Atw,d.Atw,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=MP FHo ct ds ⟨s,side⟩ V P inj (fun y h=>(AwS y (sub h)).1)
  (fun y h=>(AwS y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(AwS y (sub h)).2.2)
  Gee (by simp) (by simp) rfl
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem SkV [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH]:Ms9:=
 SkS ubQ.ub2.Wz.vP.AAA.IDE
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitScalarTickets65
