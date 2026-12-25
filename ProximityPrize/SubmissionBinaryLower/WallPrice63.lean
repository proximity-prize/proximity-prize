import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6435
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
 linarith only[hr,hg,hH,hK,he.2,hi.1,hv.2,hl,hc,nf]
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
  ·linarith only[h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu,nf]
  ·linarith only[h,a1.1,a1.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
  ·have pos:0<G:=by omega
   unfold wallFee63
   rw[if_pos pos]
   rcases size with h16|h32|h64|hbig <;>
    split <;> first | omega | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases ii:i=1<;> first | omega | by_cases f:r≤11<;>by_cases g:r≤23<;>by_cases k:(r-e)/2≤4<;>omega
  ·linarith only[h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
 obtain ⟨h2,h4⟩:=hc2 h
 linarith only[h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
