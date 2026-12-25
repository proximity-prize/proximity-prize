import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6435
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 53 (.v 3))) (.mul 36 (.v 4))) (.mul 42 (.v 5))) (.mul 22 (.v 6))) (.mul 6 (.v 7))) (.mul 9 (.v 8))) (.sub (.mul 79 (.v 0)) (.mul 51 (.v 1)))
private noncomputable def fr1:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr2:FQ.R:=.le (.v 9) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.k 16) (.v 9)
private noncomputable def fr4:FQ.R:=.le (.neg (.v 1)) (.v 2)
private noncomputable def fr5:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr7:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.neg (.v 9)) (.v 7)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.v 4) (.v 9)
private noncomputable def fr12:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 10))) (.v 4)
private noncomputable def fr13:FQ.R:=.le (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.sub (.mul 2 (.v 2)) (.v 10))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr16:FQ.R:=.eq (.v 10) (.sub (.add (.mul 2 (.v 4)) (.v 11)) (.v 3))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr18:FQ.R:=.le (.v 10) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 0)))
private noncomputable def fr19:FQ.R:=.le (.v 0) (.v 11)
private noncomputable def fr20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr21:FQ.R:=.eq (.add (.sub (.v 2) (.v 3)) (.v 10)) (.v 4)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr23:FQ.R:=.le (.mul 5 (.v 10)) (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 1))) (.k 2))
private noncomputable def fr24:FQ.R:=.le (.mul 2 (.v 4)) (.add (.sub (.v 2) (.v 3)) (.v 10))
private noncomputable def fr25:FQ.R:=.le (.mul 2 (.v 4)) (.mul 3 (.v 6))
private noncomputable def fr26:FQ.R:=.le (.add (.mul 15 (.v 4)) (.mul 12 (.v 9))) (.mul 30 (.v 6))
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 9)) (.v 4)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10],[1,53,17,11,8,42,122,79,6,22,9]⟩]
private theorem frk0:FQ.allOk 10 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr11,fr12,fr13,fr9,fr8,fr14,fr5,fr15,fr3,fr16,fr17,fr7,fr6,fr18,fr19,fr20,fr10],[10,(-259),49,138,220,60,0,420,96,199,(-334),0,0,96,0,238,0,90]⟩,⟨[fr0,fr11,fr21,fr22,fr13,fr9,fr14,fr5,fr15,fr3,fr16,fr17,fr7,fr6,fr18,fr23,fr19,fr20,fr10],[5,(-56),98,30,69,110,0,210,48,56,(-167),0,0,48,0,0,119,0,45]⟩,⟨[fr0,fr11,fr24,fr13,fr9,fr8,fr14,fr5,fr15,fr3,fr16,fr17,fr7,fr6,fr18,fr23,fr19,fr20,fr10],[5,(-50),40,0,110,30,0,182,0,20,(-103),0,0,112,73,14,103,0,45]⟩,⟨[fr0,fr25,fr26,fr27,fr13,fr9,fr8,fr14,fr5,fr15,fr3,fr16,fr17,fr7,fr6,fr18,fr23,fr19,fr20,fr10],[15,0,11,235,60,0,90,0,562,0,512,(-373),0,0,272,143,34,373,0,135]⟩]
private theorem frk1:FQ.allOk 12 frc1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false



set_option Elab.async false
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
structure WallPoint6434 (K r w e v i a H G:ℤ):Prop where
 hH:16≤H
 ha:0≤a
 hi:0 ≤ i∧i≤1
 hv:0≤v∧v+i≤1
 he:0≤e∧e≤1
 hr:0 ≤ r
 hp:(r-e) % 2=0
 hK : -i≤K
 hshift:2*w-r-6*i≤4*K
 hv1:v=1 → w+4≤2*K∧a=1∧1 ≤ r
 hm:4∣K-r+w
 hG:0=G∨H≤G
variable {K r w e v i a H G L c:ℤ}

def wallFee63 (H G e:ℤ):ℤ:=if H=64 then (if 0<G then e else 0) else 0
def wallPrice63 (H K r _w G e c L i v:ℤ):Prop :=
 79*v-51*i≤8*K+53*r-36*G-42*e+22*c+6*L+9*wallFee63 H G e
private lemma fee63nonneg (H G e:ℤ) (n:0≤e) : 0≤wallFee63 H G e:=by
 unfold wallFee63
 split_ifs <;> omega
theorem WallPoint6434.zero63 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice63 H K r w 0 e c L i v:=by
 intro hc
 have nf:=fee63nonneg H 0 e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 by_cases vv:v=1
 ·obtain ⟨r2,wn,wk⟩:=vh vv
  have st:=(hv1 vv).1
  rcases cost with h|h|h <;> by_cases hw:w<0 <;> omega
 have vz:v=0:=by omega
 by_cases hw:w<0 <;> rcases cost with h|h|h <;>
  first | omega | by_cases ix:i=1<;>by_cases ex:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.far63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 exact Int.not_lt.mp fun ζ=>FQ.f10 frk0 0 ⟨ζ,hr,hg,hH,hK,he.2,hi.1,hv.2,hl,hc,nf,trivial⟩
theorem WallPoint6434.near63 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 have link:4*v≤2*r:=by by_cases vv:v=1<;>omega
 rcases casesG with h|h
 ·have u:=l1 h
  rcases l3 h with a1|a1|a1 <;>
   first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,u,link,so,nf] |
     by_cases vv:v=1<;> by_cases ee:e=1<;> by_cases rr:r=1<;> omega
 obtain ⟨cc,cc'⟩:=hc2 h
 rcases l2 with a1|a1 <;>
  first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,l0,cc,cc',link,so,nf] |
    by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.main63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have va:v≤a:=by by_cases vv:v=1<;>omega
 have hu:v≤1:=by omega
 rcases casesG with h|h
 ·rcases g1 h with a1|a1|a1|a1
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk1 0 ⟨ζ,h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu,nf,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk1 1 ⟨ζ,h,a1.1,a1.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
  ·have pos:0<G:=by omega
   unfold wallFee63
   rw[if_pos pos]
   rcases size with h16|h32|h64|hbig <;>
    split <;> first | omega | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases ii:i=1<;> first | omega | by_cases f:r≤11<;>by_cases g:r≤23<;>by_cases k:(r-e)/2≤4<;>omega
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk1 2 ⟨ζ,h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
 obtain ⟨h2,h4⟩:=hc2 h
 exact Int.not_lt.mp fun ζ=>FQ.f12 frk1 3 ⟨ζ,h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
