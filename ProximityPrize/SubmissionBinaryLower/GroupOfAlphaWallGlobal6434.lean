import ProximityPrize.SubmissionBinaryLower.WallMass12869
import ProximityPrize.SubmissionBinaryLower.WallMass6469
import ProximityPrize.SubmissionBinaryLower.TSharp68
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.WallPrice64
import ProximityPrize.SubmissionBinaryLower.WallMass12868



set_option Elab.async false
section
set_option maxHeartbeats 3500000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.first (q:WallPoint6434 K r w e v i a H G)
  (h0:G=0 → w ≤ r+i∧(i=1 → e=0))
  (hmain:0<G → r<w → (w≤2*r+i-4*v∧w-3*i≤2*K) ∨
    (i=1∧w=r+1∧K = -1∧r≤1)) :
  0≤K+r-2*e-w+2*v+2*i:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,hG⟩
 rcases hG with hz|hn
 ·obtain ⟨hw,hie⟩:=h0 hz.symm
  by_cases h1:e=1<;>omega
 ·by_cases hw:w ≤ r
  ·by_cases h1:e=1<;>by_cases h2:i=1<;>omega
  ·rcases hmain (by omega) (by omega) with ⟨hw1,hw2⟩|bad
   ·by_cases h1:e=1<;>by_cases h2:i=1<;>omega
   ·omega
def wallPrice53 (_H K r _w G e c L i v:ℤ):Prop :=
 405*v-439*i≤44*K+293*r-198*G-249*e+120*c+33*L
def wallPrice61 (_H K r _w G e c L i v:ℤ):Prop :=
 420*v-320*i≤44*K+291*r-198*G-150*e+124*c+33*L
theorem WallPoint6434.zero (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice53 H K r w 0 e c L i v:=by
 intro hc
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice53
 have vu:v≤1:=by omega
 have re:e≤r:=by omega
 by_cases vv:v=1
 ·obtain ⟨h2,hw,hp1⟩:=vh vv
  have st:=(hv1 vv).1
  by_cases wn:w<0<;>rcases cost with h|h|h<;>first | omega | by_cases ex:e=1<;>by_cases eq:r≤4<;>omega
 have vz:v=0:=by omega
 have one:i=0 → r=1 → 1≤K:=by
  intro i0 r1
  by_contra! bad
  have z:K=0:=by omega
  by_cases t:w<0<;>omega
 have bonus:i=0 → r=1 → 3≤5*K+3*L+11*c:=by
  intro iz ro
  have kv:=one iz ro
  have non:0≤K-r+w:=by by_cases t:w<0<;>omega
  have bnd:K-r+w≤K:=by omega
  rcases cost with h|h|h
  ·by_cases sm:K≤3
   ·have z:K-r+w=0:=by omega
    omega
   linarith only[h,bnd,hc,sm]
  ·omega
  ·omega
 by_cases wi0:w<0<;>rcases cost with h|h|h <;>
  first | omega | by_cases ix:i=1<;>by_cases ex:e=1<;>by_cases rr:r=1<;>first | omega | by_cases k0:K≤3<;>omega
theorem WallPoint6434.far53 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice53 H K r w G e c L i v:=by
 unfold wallPrice53
 linarith only[hr,hg,q.hH,q.hK,q.he.2,q.hi.1,q.hv.2,hl,hc]
theorem WallPoint6434.near (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice53 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice53
 have rw:3*w≤2*r+3*i-4*v:=by linarith only[kr,so]
 have re:e+2*v≤ r:=by
  clear * - hp hr he hv hi sv hvr
  by_cases x:v=1
  ·have:=sv x; have:=hvr x; omega
  omega
 have vu:v≤1:=by omega
 rcases casesG with h|h
 ·have hh:=l1 h
  rcases l3 h with h3|h3|h3
  ·linarith only[h3,kr,h,rw,hc,hH,hv.1,hi.1,he.2,hv.2,hh]
  ·have eo:H+2*e≤2*r+4*i:=by
    obtain ⟨n,hn⟩:=hd
    clear * - hn hp h3 h he hi
    omega
   clear * - eo h hh kr rw hc hi hv he hH hp vu sv ei
   have round:r=9 → w≤6+i-v*2:=by intro rr; by_cases vv:v=1<;>omega
   by_cases vv:v=1<;>by_cases ii:i=1<;>by_cases ee:e=1<;>first | omega | by_cases small:H=16<;>first | omega | by_cases lowr:r=9<;>omega
  ·by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases y:r=1<;>omega
 ·obtain ⟨h2,h4⟩:=hc2 h
  have link:i+v≤e:=by by_cases t:i=1<;>by_cases z:v=1<;>omega
  rcases l2 with h3|h3 <;>
   first | linarith only[h3,kr,rw,h2,h4,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2,l0,link] | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.main (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨64≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice53 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 have va:v≤a:=by by_cases vv:v=1<;>omega
 have hu:v≤1:=by omega
 unfold wallPrice53
 rcases casesG with h|h
 ·rcases g1 h with p|p|p|p
  ·linarith only[h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu]
  ·linarith only[h,p.1,p.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
  ·have low:7*H+6*a+8*v-6*i≤10*r:=by linarith only[h,p,we,so]
   clear * - hd hH size low p h we l0 hc he hp hi hv ha va hu
   by_cases vv:v=1<;>by_cases ii:i=1<;>by_cases ee:e=1<;>first | omega | rcases size with h16|h32|h64<;>first | omega | by_cases sm:r≤11<;>by_cases hd:r≤22<;>first | omega | by_cases hh:H≤80<;>first | omega | by_cases hx:H=64<;>first | omega | by_cases hy:r≤45<;>first | omega | by_cases hz:r=45<;>omega
  ·linarith only[h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
 ·obtain ⟨h2,h4⟩:=hc2 h
  linarith only[h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
theorem WallPoint6434.zero61 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice61 H K r w 0 e c L i v:=by
 intro hc
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice61
 have vu:v≤1:=by omega
 have re:e≤r:=by omega
 by_cases vv:v=1
 ·obtain ⟨h2,hw,hp1⟩:=vh vv
  have st:=(hv1 vv).1
  by_cases wn:w<0<;>rcases cost with h|h|h<;>first | omega | by_cases ex:e=1<;>by_cases eq:r≤4<;>omega
 have vz:v=0:=by omega
 by_cases wi0:w<0<;>rcases cost with h|h|h <;>
  first | omega | by_cases ix:i=1<;>by_cases ex:e=1<;>by_cases rr:r=1<;>first | omega | by_cases k0:K≤3<;>omega
theorem WallPoint6434.far61 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice61 H K r w G e c L i v:=by
 unfold wallPrice61
 linarith only[hr,hg,q.hH,q.hK,q.he.2,q.hi.1,q.hv.2,hl,hc]
theorem WallPoint6434.near61 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice61 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice61
 have rw:3*w≤2*r+3*i-4*v:=by linarith only[kr,so]
 have re:e+2*v≤ r:=by
  clear * - hp hr he hv hi sv hvr
  by_cases x:v=1
  ·have:=sv x; have:=hvr x; omega
  omega
 have vu:v≤1:=by omega
 rcases casesG with h|h
 ·have hh:=l1 h
  rcases l3 h with h3|h3|h3
  ·linarith only[h3,kr,h,rw,hc,hH,hv.1,hi.1,he.2,hv.2,hh]
  ·have eo:H+2*e≤2*r+4*i:=by
    obtain ⟨n,hn⟩:=hd
    clear * - hn hp h3 h he hi
    omega
   clear * - eo h hh kr rw hc hi hv he hH hp vu sv ei
   by_cases vv:v=1<;>by_cases ii:i=1<;>by_cases ee:e=1<;>first | omega | by_cases small:H=16<;>first | omega | by_cases lowr:r=9<;>omega
  ·by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases y:r=1<;>omega
 ·obtain ⟨h2,h4⟩:=hc2 h
  have link:i+v≤e:=by by_cases t:i=1<;>by_cases z:v=1<;>omega
  rcases l2 with h3|h3 <;>
   first | linarith only[h3,kr,rw,h2,h4,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2,l0,link] | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.main61 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨64≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice61 H K r w G e c L i v:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,_⟩
 have va:v≤a:=by by_cases vv:v=1<;>omega
 have hu:v≤1:=by omega
 unfold wallPrice61
 rcases casesG with h|h
 ·rcases g1 h with p|p|p|p
  ·linarith only[h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu]
  ·linarith only[h,p.1,p.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
  ·have low:7*H+6*a+8*v-6*i≤10*r:=by linarith only[h,p,we,so]
   clear * - hd hH size low p h we l0 hc he hp hi hv ha va hu
   by_cases vv:v=1<;>by_cases ii:i=1<;>by_cases ee:e=1<;>first | omega | rcases size with h16|h32|h64<;>first | omega | by_cases sm:r≤11<;>by_cases hd:r≤22<;>first | omega | by_cases hh:H≤80<;>first | omega | by_cases hx:H=64<;>first | omega | by_cases hy:r≤45<;>first | omega | by_cases hz:r=45<;>omega
  ·linarith only[h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
 ·obtain ⟨h2,h4⟩:=hc2 h
  linarith only[h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private lemma wall_point {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (H b:ℤ) (hH:16≤H) (hdiv:16∣H)
  (hg:H∣n.secondNumerator) (hz:H∣n.secondDenominator):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let K:=n.determinantRoot
  H*b=4*(n.secondDenominator+K-r+w) →
  WallPoint6434 K r w n.finalSource kind.threeCredit kind.lowAllowance n.leading H n.secondNumerator:=by
 intro r w K hb
 obtain ⟨hr_eq,_,hK,hshift,_,_,hi,hv,hv1,_⟩:=wall1_basic pr
 have he:=pr.second_source_simple
 have vlo:kind.threeCredit+kind.lowAllowance≤1:=by
  rcases hv with h|h
  ·omega
  ·have:=(hv1 h).1
   omega
 have hn:=pr.second_numerator_nonneg
 have hg':0=n.secondNumerator∨H≤n.secondNumerator:=by
  rcases eq_or_lt_of_le hn with h|h
  ·exact Or.inl h
  ·exact Or.inr (Int.le_of_dvd h hg)
 have hr:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hp:0<n.secondNumerator:=by omega
  by_cases hc:n.secondNumerator≤n.crossPolynomial
  ·have hh:=(wall1_caseB_ge pr hp hc).2.1
   omega
  ·exact (wall1_caseB_lt pr hp (by omega)).2.2.1
 have hm:4∣K-r+w:=by
  obtain ⟨qH,hqH⟩:=hdiv
  obtain ⟨qz,hqz⟩:=hz
  have hh:H*b=4*(H*qz+K-r+w):=by rw[← hqz];exact hb
  rw[hqH] at hh
  refine ⟨qH*(b-4*qz), ?_⟩
  linarith only[hh]
 exact ⟨hH,pr.leading_nonneg,by omega,by omega,by omega,hr,by unfold r;omega,hK,hshift,
  fun h=> ⟨(hv1 h).2.2.1,(hv1 h).2.1,(hv1 h).2.2.2.1⟩,hm,hg'⟩
theorem local_wall1_I_mass {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j) (b:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  H∣G→H∣n.secondDenominator →
  H*b=4*(n.secondDenominator+K-r+w) →
  0≤K+r-2*n.finalSource-w+2*kind.threeCredit+2*kind.lowAllowance:=by
 intro H r w G K hg hz hb
 obtain ⟨hH,hd,_,_⟩:=H_properties j hj
 have q:=wall_point pr H b hH hd hg hz hb
 apply q.first
 ·intro h
  obtain ⟨_,_,hi,hw,_,_⟩:=wall1_caseA_bounds pr h
  exact ⟨hw,hi⟩
 ·intro hp hw
  have:=q.hG
  obtain ⟨_,_,_,_,hmain⟩:=wall1_caseC_dichotomy pr (by omega) hw
  rcases hmain with h|h
  ·exact Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
  ·exact Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
theorem local_wall1_II_6434 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (sharp:n.secondNumerator=0 → 2*n.terminalDenominator+n.finalSource=1 →
   n.secondNumerator-n.firstDirection=1 → n.determinantRoot≤1)
  (j:ℕ) (hj:4≤j) (b Λ c extra:ℤ)
  (hs:4*kind.threeCredit-3*kind.lowAllowance≤n.resultantDirection):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  (G=H→0<b→b % 4≠2∧b % 4≠3) →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧(G=H→2*H≤Λ)∧(G=H→4≤ν→6*H≤Λ)) →
  0≤extra → n.secondDenominator≤extra → (G=0 → b=1 → H≤extra) →
  wallPrice53 H K r w G e c (Λ+extra) δ v ∧ wallPrice61 H K r w G e c (Λ+extra) δ v ∧ wallPrice65 H K r w G e c (Λ+extra) δ v:=by
 intro H r w δ v G K e hg hz hc hb hlo hev hno near extra0 cover simple
 obtain ⟨hH,hd,_,hsize⟩:=H_properties j hj
 have q:=wall_point pr H b hH hd hg hz hb
 obtain ⟨hc0,hcases,h2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hg hc
 rcases hcases with h0|hpos
 ·obtain ⟨_,_,ei,wi,neg,vh⟩:=wall1_caseA_bounds pr h0
  have cost: -4*(K-r+w)≤3*Λ∨4*(K-r+w)≤Λ∨ -(c+extra)≤Λ:=by
   by_cases zz:n.secondDenominator=0
   ·rw[zz,zero_add] at hb
    by_cases hn:b<0
    ·have ht:b≤ -1:=by omega
     exact Or.inr (Or.inl (by nlinarith only[ht,hb,hlo,hH]))
    by_cases hi:3≤b
    ·left
     nlinarith only[hi,hb,hlo,hH]
    right;right
    by_cases ho:b=1
    ·have:=simple h0 ho
     omega
    have:=hev (by omega)
    omega
   have pos:0<n.secondDenominator:=lt_of_le_of_ne pr.second_denominator_nonneg (Ne.symm zz)
   have:=Int.le_of_dvd pos hz
   exact Or.inr (Or.inr (by omega))
  change WallPoint6434 K r w e v δ n.leading H G at q
  rw[h0] at q
  rw[h0]
  /- At a zero of G the bonus is only needed to pay a possible negative
  logarithmic order. It can be added to that order at coefficient 33. -/
  have shift: -4*(K-r+w)≤3*(Λ+extra)∨4*(K-r+w)≤Λ+extra∨ -c≤Λ+extra:=by
   rcases cost with h|h|h<;>omega
  have pdiv (d:ℤ) (dvd:4*d∣H) : d∣K-r+w:=by
   obtain ⟨u,hu⟩:=dvd
   obtain ⟨v,hv⟩:=hz
   have h4:H*b=4*(H*v+K-r+w):=by rw[←hv];exact hb
   rw[hu] at h4
   refine ⟨u*(b-4*v),?_⟩
   linarith only[h4]
  have p8:32≤H → 8∣K-r+w:=by
   intro high
   have up:5≤j:=by
    by_contra! k
    have pp:(2:ℕ)^j≤2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold H at high;omega
   apply pdiv
   have dd:(2:ℤ)^5∣(2:ℤ)^j:=pow_dvd_pow _ up
   unfold H;push_cast;exact dd
  have p16:64≤H → 16∣K-r+w:=by
   intro high
   have up:6≤j:=by
    by_contra! k
    have pp:(2:ℕ)^j≤2^5:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold H at high;omega
   apply pdiv
   have dd:(2:ℤ)^6∣(2:ℤ)^j:=pow_dvd_pow _ up
   unfold H;push_cast;exact dd
  have p32:128≤H → 32∣K-r+w:=by
   intro high
   have up:7≤j:=by
    by_contra! k
    have pp:(2:ℕ)^j≤2^6:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold H at high;omega
   apply pdiv
   have dd:(2:ℤ)^7∣(2:ℤ)^j:=pow_dvd_pow _ up
   unfold H;push_cast;exact dd
  have p64:256≤H → 64∣K-r+w:=by
   intro high
   have up:8≤j:=by
    by_contra! k
    have pp:(2:ℕ)^j≤2^7:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold H at high;omega
   apply pdiv
   have dd:(2:ℤ)^8∣(2:ℤ)^j:=pow_dvd_pow _ up
   unfold H;push_cast;exact dd
  exact ⟨q.zero wi ei neg vh shift hc0, q.zero61 wi ei neg vh shift hc0,
    q.zero65 p8 p16 p32 p64 wi ei neg vh (sharp h0) shift hc0⟩
 suffices good:wallPrice53 H K r w G e c Λ δ v ∧ wallPrice61 H K r w G e c Λ δ v ∧ wallPrice65 H K r w G e c Λ δ v by
  unfold wallPrice53 wallPrice61 at good ⊢
  exact ⟨by linarith only[good.1,extra0], by linarith only[good.2.1,extra0],good.2.2.increase extra0⟩
 have hgH:H≤G:=by omega
 have hp:0<G:=by omega
 have hz0:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 rw[hz0,zero_add] at hb
 have so:4*v-3*δ≤2*K-w:=by
  linarith only[hs,pr.S_eq,pr.det_eq]
 have sv:v=1→e=1:=by
  intro hv
  have nd:kind.isNode=1:=by
   change kind.threeCredit=1 at hv
   cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hv ⊢
  exact (pr.originY1 nd).trans (if_pos hp)
 have hb64:32<H → 64∣H:=by
  intro up
  have j6:6≤j:=by
   by_contra! bad
   have small:2^j≤(2:ℕ)^5:=Nat.pow_le_pow_right (by decide) (by omega)
   change 32<((2^j:ℕ):ℤ) at up
   omega
  have hh:(2:ℕ)^6∣2^j:=pow_dvd_pow 2 j6
  change (64:ℕ)∣2^j at hh
  dsimp only[H]
  exact_mod_cast hh
 have hsplit:H=16∨H=32∨H=64∨128≤H:=by
  by_cases hh:32<H
  ·have:=hb64 hh;omega
  omega
 have sz65:sizes65 H:=by
  unfold sizes65
  change ((2^j:ℕ):ℤ)=16∨((2^j:ℕ):ℤ)=32∨((2^j:ℕ):ℤ)=64∨((2^j:ℕ):ℤ)=128∨((2^j:ℕ):ℤ)=256∨512≤((2^j:ℕ):ℤ)
  by_cases high:9≤j
  ·have hh:512≤(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<2) high
   omega
  interval_cases j <;> norm_num
 have close:0<n.leading+2*G-w-r →
   0<G+n.firstDenominator-n.crossPolynomial→(v=1→2≤r) →
   wallPrice53 H K r w G e c Λ δ v ∧ wallPrice61 H K r w G e c Λ δ v ∧ wallPrice65 H K r w G e c Λ δ v:=by
  intro lf ls vr
  obtain ⟨hb0,ν,hn,hmin,hl,hl2,hl6⟩:=near hp lf ls
  have kr:K=r-w:=by rw[hb0,mul_zero] at hb;omega
  have hh:0≤H*(ν-ν % 2):=mul_nonneg (by omega) (by omega)
  have af:=pr.leading_nonneg
  have ai:=pr.first_denominator_nonneg
  have heq:=(wall1_basic pr).1
  have ho:=pr.source_lower
  have hν:H*ν≤Λ+H:=by
   have hle:ν≤ν-ν%2+1:=by omega
   nlinarith only[hle,hH,hl]
  have hl2':4*(2*G-w-r)≤Λ+H∨4*G-2*(r+δ)≤Λ+H:=by
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)
    with ⟨h,_⟩|⟨h,_⟩<;>rw[h] at hmin<;>omega
  have hl3':G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+δ)≤3*H∨6*H≤Λ:=by
   intro gj
   by_cases h4:4≤ν
   ·exact Or.inr (Or.inr (hl6 gj h4))
   have hu:H*ν≤3*H:=by nlinarith only[show ν≤3 by omega,hH]
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)
    with ⟨h,_⟩|⟨h,_⟩<;>rw[h] at hmin<;>omega
  have hei:δ=1→e=1:=(wall1_basic pr).2.2.2.2.2.2.2.2.2 hp
  -- With small total order, the next admissible even contact
  -- already reaches four times the order of the second numerator.
  have integral69:2*H≤G → 2*(r+δ)<H → 4*G≤Λ:=by
   intro deep small
   have hk:=q.hK
   have hδ:=q.hi
   have upper:4*G-H<H*ν:=by
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)
     with ⟨h,_⟩|⟨h,_⟩<;>rw[h] at hmin<;>omega
   obtain ⟨u,hu⟩:=hg
   have low:4*u≤ν:=by
    by_contra! bad
    have h':H*ν≤H*(4*u-1):=mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith only[h',upper,hu]
   have next:H*(4*u)≤H*(ν-ν%2):=mul_le_mul_of_nonneg_left (by omega) (by omega)
   linarith only[next,hu,hl]
  exact ⟨q.near hd so sv hgH hc0 h2 hpos kr vr (by omega) hl2 hl2' hl3' hb64 hei,
    q.near61 hd so sv hgH hc0 h2 hpos kr vr (by omega) hl2 hl2' hl3' hb64 hei,
    q.near65 sz65 hd so sv hgH hc0 h2 hpos kr vr (by omega) hl2 hl2' hl3' integral69 hb64 hei⟩
 by_cases hw:w≤r
 ·by_cases hr:G≤r
  ·have hv:=q.hv
   have he:=q.he
   have hi:=q.hi
   have k:=q.hK
   by_cases fr:2*G≤ w+r
   ·exact ⟨q.far53 so hgH hr hc0 hlo (Or.inl fr), q.far61 so hgH hr hc0 hlo (Or.inl fr),
    q.far65 so hgH hr hc0 hlo (Or.inl fr)⟩
   by_cases hcg:G≤n.crossPolynomial
   ·have gr:=(wall1_caseB_ge pr hp hcg).2.1
    exact ⟨q.far53 so hgH hr hc0 hlo (Or.inr gr), q.far61 so hgH hr hc0 hlo (Or.inr gr),
    q.far65 so hgH hr hc0 hlo (Or.inr gr)⟩
   obtain ⟨_,_,_,ls,vr⟩:=wall1_caseB_lt pr hp (lt_of_not_ge hcg)
   have:=q.ha
   exact close (by omega) ls vr
  ·have hc':n.crossPolynomial<G:=by
    by_contra! h
    have h3:=(wall1_caseB_ge pr hp h).2.1
    have:=q.hi
    omega
   obtain ⟨_,_,_,ls,vr⟩:=wall1_caseB_lt pr hp hc'
   have:=q.ha
   exact close (by omega) ls vr
 obtain ⟨_,_,_,_,hmain⟩:=wall1_caseC_dichotomy pr (by omega) (by omega)
 rcases hmain with ⟨we,_,w1,w2,w5,_⟩|⟨_,hv,_,_,_,lf,ls⟩
 ·have hg1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤Λ)∨4*(K-r+w)=5*G∨2*G≤K-r+w:=by
   intro gh
   by_cases hb1:b≤1
   ·left
    nlinarith only[hb,hb1,gh,hH]
   obtain ⟨hno2,hno3⟩:=hno gh (by omega)
   by_cases hb4:b=4
   ·exact Or.inr (Or.inl ⟨by rw[hb4] at hb;linarith only[hb,gh],hev (by omega)⟩)
   by_cases hb5:b=5
   ·exact Or.inr (Or.inr (Or.inl (by rw[hb5] at hb;linarith only[hb,gh])))
   have hb8:8≤b:=by omega
   exact Or.inr (Or.inr (Or.inr (by nlinarith only[hb,hb8,hH,gh])))
  have hd256:1024≤H → 256∣H:=by
   intro large
   have up:8≤j:=by
    by_contra! k
    have b:(2:ℕ)^j≤2^7:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold H at large;omega
   have d:(2:ℤ)^8∣(2:ℤ)^j:=pow_dvd_pow _ up
   unfold H;push_cast;exact d
  have hei:δ=1→e=1:=(wall1_basic pr).2.2.2.2.2.2.2.2.2 hp
  exact ⟨q.main so hsize hd hc0 h2 hpos (by omega) we w1 w2 w5 hei hlo hg1,
    q.main61 so hsize hd hc0 h2 hpos (by omega) we w1 w2 w5 hei hlo hg1,
    q.main65 so hsplit sz65 hd hd256 hc0 h2 hpos (by omega) we w1 w2 w5 hei sv hlo hg1⟩
 ·exact close lf ls (by intro hv';omega)
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def Wall1RowMass6435 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 524288+zDen+2*degY≤degK/2+degU+degR+2*nThree+2*nLow
def Wall1RowI6434 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 Wall1PoleRow6435 degR zDen degK degU degY nLow nThree ∧
 524288+zDen+2*degY≤degK/2+degU+degR+2*nThree+2*nLow
def Wall1RowII6434 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 48*524288+4*zDen+128≤8*degK+64*degU-39*degY+96*nLow-96*nThree ∨
 (degY≤18560 ∧ 3*(384*524288+32*zDen+2048)≤3*(44*degK+544*degU-432*degY+88*nLow-744*nThree)+480*(17408+1*degY)) ∨
 (18624≤degY ∧ 144*524288+4*zDen+768≤20*degK+208*degU-219*degY+40*nLow-496*nThree) ∨
 (degY≤2560 ∧ 232*524288+36*zDen+2560≤28*degK+328*degU+335*degY+56*nLow-640*nThree) ∨
 (2560≤degY ∧ degY≤9344 ∧ 20*(384*524288+0*zDen+4096)≤20*(44*degK+544*degU-528*degY+88*nLow-768*nThree)+1168*(0+11*degY)) ∨
 (9472≤degY ∧ degY≤11904 ∧ 25*(384*524288+56*zDen+4096)≤25*(44*degK+544*degU-542*degY+88*nLow-768*nThree)+1104*(0+13*degY)) ∨
 (12032≤degY ∧ degY≤14208 ∧ 255*(864*524288+216*zDen+9216)≤255*(96*degK+1256*degU-1322*degY+192*nLow-1752*nThree)+1376*(13056+128*degY)) ∨
 (14336≤degY ∧ 720*524288+180*zDen+7680≤80*degK+1072*degU-1095*degY+160*nLow-1504*nThree) ∨
 (256≤degY ∧ degY≤8192 ∧ 5*(912*524288+132*zDen+19456)≤5*(104*degK+1320*degU-1371*degY+1392*nLow-1856*nThree)+1792*(400+2*degY)) ∨
 (8448≤degY ∧ 1824*524288+256*zDen+38912≤208*degK+2680*degU-2780*degY+2848*nLow-3744*nThree) ∨
 (512≤degY ∧ degY≤3584 ∧ 3*(816*524288+116*zDen+34816)≤3*(92*degK+1184*degU-1227*degY+1104*nLow-1656*nThree)+1496*(0+1*degY)) ∨
 (4096≤degY ∧ 816*524288+116*zDen+34816≤92*degK+1192*degU-1227*degY+1168*nLow-1672*nThree) ∨
 (1024≤degY ∧ degY≤3072 ∧ 8*(768*524288+112*zDen+65536)≤8*(88*degK+1112*degU-1124*degY+176*nLow-2400*nThree)+2192*(0+1*degY)) ∨
 (4096≤degY ∧ 864*524288+120*zDen+73728≤100*degK+1256*degU-1258*degY+200*nLow-1792*nThree) ∨
 (2048≤degY ∧ degY≤2048 ∧ 1*(528*524288+132*zDen+90112)≤1*(60*degK+768*degU-811*degY+120*nLow-1080*nThree)+1472*(1+0*degY)) ∨
 (4096≤degY ∧ 432*524288+68*zDen+73728≤48*degK+632*degU-615*degY+96*nLow-904*nThree)
private theorem simple54 {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q) (Rz:hasseR J E P Q=0)
  (hJ:J.rootMultiplicity x=0)
  (hg:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (nz:(J*E).derivative≠0):1≤(J*E).derivative.rootMultiplicity x:=by
 have hn:hasseRNum J E P Q=0:=by
  by_contra hne
  exact (hasseR_ne_zero_iff J E P Q Jn Pn).mpr hne Rz
 have hQ:Q.rootMultiplicity x=0:=by
  by_contra hnq
  have hP:Polynomial.X-C x∣P:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Pn];omega
  have hQ:Polynomial.X-C x∣Q:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 have hP:P.rootMultiplicity x=1:=by omega
 have je:J.eval x≠0:=fun h=>by
  have:1≤J.rootMultiplicity x:=(le_rootMultiplicity_iff Jn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have qe:Q.eval x≠0:=fun h=>by
  have:1≤Q.rootMultiplicity x:=(le_rootMultiplicity_iff Qn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,hp,hd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 rw[hP,pow_one] at hp
 have p0:P₀.eval x≠0:=fun h=>hd (dvd_iff_isRoot.mpr h)
 have pe:P.eval x=0:=by rw[hp];simp
 have pd:P.derivative.eval x≠0:=by
  rw[hp,derivative_mul,derivative_X_sub_C]
  simpa using p0
 have d:hasseD 1 J E=(J*E).derivative:=by
  unfold hasseD;rw[hasseDeriv_one,derivative_mul];ring
 have h:=congrArg (Polynomial.eval x) hn
 simp only[hasseRNum,hasseW,derivative_mul,eval_add,eval_mul,eval_zero,pe,mul_zero,zero_mul,
   add_zero,zero_add,d] at h
 apply (le_rootMultiplicity_iff nz).mpr
 rw[pow_one]
 apply dvd_iff_isRoot.mpr
 change (J*E).derivative.eval x=0
 rw[derivative_mul,eval_add,eval_mul,eval_mul]
 exact (mul_eq_zero.mp h).resolve_right
  (mul_ne_zero (mul_ne_zero pd qe) (mul_ne_zero je pd))
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
private theorem deriv54 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L) :
  4*(∑ x∈sites,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ)) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H; rw[pow_add]; rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=native_locator_power_split (j+2) (by omega)
 have cap:=beta_level_derivative_cap (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have hden:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have h4cap:4*(H*(J*e).derivative.natDegree)≤4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2))) ≤ source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have hmul2:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at hmul2
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[hden]; ring
  rw[h1,h2] at hmul2
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have mass:=sum_multiplicities_le_degree (J.map jK*e.map jK).derivative sites
 have deg:=mass.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[diff,natDegree_map_eq_of_injective hjK]).le
 have all:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H deg)).trans h4cap
 rw[← Finset.mul_sum]
 exact_mod_cast all
theorem native_terminal_wall1_mass_global_6435
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<512401)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1RowMass6435 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.terminalY_ne B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have ratioN:wall1NormalizedV A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=> ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let sites:Finset L:=
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  (terminalSupport yV ∪ alphaThreeSites D)
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_th:alphaThreeSites D ⊆ sites:=by intro x hx;simp[sites,hx]
 have hpoint: ∀ x∈sites,
   0≤ord x kV+(2*ord x dV+ord x yV)-2*ord x yV -
    (ord x gV-ord x rV)+2*alphaThreeCredit D x+2*squarePolarAllowance D x:=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  apply local_wall1_I_mass pr j level (ord x root) hGdiv hzdiv hb_eq
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
  terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
  terminal_sum_degree yV sites hsub_y,Finset.sum_const_zero] at hsum
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hInt:
   2*(524288+(B.den.natDegree:ℤ)+2*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ≤
    spatialDegree (nativeDeterminantValue p q r) +
    2*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) +
    2*spatialDegree R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ):=by
  rw[hth_sum,hdG,hdY,hdR] at hsum
  linarith only[hsum,hlow_sum,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 dsimp only[Wall1RowMass6435]
 push_cast
 linarith only[hQ]
theorem native_terminal_wall1_I_global_6434
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<512401)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1RowI6434 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 refine ⟨native_terminal_wall1_pole_global_6435 data p0 bn qn p2 q2 r2 Tn norm
  width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn, ?_⟩
 exact native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
  width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
theorem native_terminal_wall1_II_global_6434
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<512401)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1RowII6434 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hEnL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=> hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=> hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let bonus (x:L):ℤ:=H*(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ)+ord x zV
 let sites:Finset L:=
  terminalSupport zV ∪
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  ((terminalSupport yV ∪ terminalSupport log) ∪ alphaThreeSites D)
 have hsub_z:terminalSupport zV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_log:terminalSupport log ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_th:alphaThreeSites D ⊆ sites:=by intro x hx;simp[sites,hx]
 have hHpos:(0:ℤ)<H:=by dsimp only[H];positivity
 have hpoint: ∀ x∈sites,
   wallPrice53 H (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log+bonus x)
    (squarePolarAllowance D x) (alphaThreeCredit D x) ∧
   wallPrice61 H (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log+bonus x)
    (squarePolarAllowance D x) (alphaThreeCredit D x) ∧
   wallPrice65 H (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log+bonus x)
    (squarePolarAllowance D x) (alphaThreeCredit D x) :=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo: -H≤H*ord x log:=by
   rw[hord_log x,hord_root x];have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0→0≤H*ord x log:=by
   intro hev;rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]);nlinarith only[h2,hHpos]
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have hEmult:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
  have hJE_of_GH:(data.pointNumbers x m).secondNumerator=H →
    JL.rootMultiplicity x=1∧eL.rootMultiplicity x=0:=by
   intro hGH
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult;have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    omega
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   have hE0:eL.rootMultiplicity x=0:=by
    rw[hz0] at hEmult;have:(eL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hEmult,hHpos]
    omega
   exact ⟨hJ1,hE0⟩
  have hno23:(data.pointNumbers x m).secondNumerator=H→0<ord x root →
    ord x root % 4≠2∧ord x root % 4≠3:=by
   intro hGH hbpos
   obtain ⟨hJ1,hE0⟩:=hJE_of_GH hGH
   rw[hord_root x] at hbpos ⊢
   constructor
   ·intro h2;exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inl h2) hRz
   ·intro h3;exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inr h3) hRz
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log ∧
     ((data.pointNumbers x m).secondNumerator=H→2*H≤H*ord x log) ∧
     ((data.pointNumbers x m).secondNumerator=H→4≤ν→6*H≤H*ord x log):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩:=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=hasse_log_near_even x hWn;nlinarith only[hne,hHpos]
   ·intro hGH
    obtain ⟨hJ1,hE0⟩:=hJE_of_GH hGH
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    have h2:=(hasse_zero_R_simple_J_near x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb0').1 (Nat.succ_le_of_lt hνpos')
    rw[hord_log x,hb0,abs_zero,sub_zero];nlinarith only[h2,hHpos]
   ·intro hGH hν4
    obtain ⟨hJ1,hE0⟩:=hJE_of_GH hGH
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    have h6:=(hasse_zero_R_simple_J_near x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb0').2 (by exact_mod_cast hν4)
    rw[hord_log x,hb0,abs_zero,sub_zero];nlinarith only[h6,hHpos]
  have hs:=data.S_order_lower_basic A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq,hv_eq] at hs
  have cov:(data.pointNumbers x m).secondDenominator≤bonus x:=by
   unfold bonus
   exact le_add_of_nonneg_left (mul_nonneg hHpos.le (Int.natCast_nonneg _))
  have ep:0≤(data.pointNumbers x m).secondDenominator:=pr.second_denominator_nonneg
  have simple:(data.pointNumbers x m).secondNumerator=0 → ord x root=1→H≤bonus x:=by
   intro hg hb
   have hj:JL.rootMultiplicity x=0:=by
    rw[hg] at hJmult
    have:= (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
    omega
   rw[hord_root x] at hb
   have nz:(JL*eL).derivative≠0:=by
    dsimp only[JL,eL]
    rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
   have m1:1≤(JL*eL).derivative.rootMultiplicity x:=
    simple54 x hJnL hPn hQn hcopPQ hRz hj hb nz
   have mev:(JL*eL).derivative.rootMultiplicity x % 2 = 0:=
    hasseW_even_mult x JL eL nz
   have m2:(1:ℤ)≤(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ):=by omega
   have ez:0≤ord x zV:=ep
   unfold bonus
   nlinarith only[m2,hHpos,ez]
  have sharp:=T60.sharp_at68 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ x
  exact local_wall1_II_6434 pr sharp j level (ord x root) (H*ord x log)
   (terminalDerivativeCharge j J x) (bonus x) hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hno23 hnear
   (ep.trans cov) cov simple
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log≤0:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 unfold Wall1RowII6434
 have hnz:(JL*eL).derivative≠0:=by
  dsimp only[JL,eL]
  rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hbonus:8*(∑ x∈sites,bonus x)≤12*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold bonus
  rw[Finset.sum_add_distrib,terminal_sum_degree zV sites hsub_z]
  have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
  rw[hdZ]
  have hev_sum:2*(∑ x∈sites,H*(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ)) =
    ∑ x∈sites,H*((JL*eL).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _ => ?_
   have hder:(JL*eL).derivative=hasseW JL eL:=by unfold hasseW; rw[derivative_mul]
   have hev:=hasseW_even_mult x JL eL (hder ▸ hnz)
   rw[hder]
   have hmul:2*((hasseW JL eL).rootMultiplicity x / 2)=(hasseW JL eL).rootMultiplicity x:=by omega
   have hmulZ:(2:ℤ)*(((hasseW JL eL).rootMultiplicity x / 2 : ℕ):ℤ)=((hasseW JL eL).rootMultiplicity x:ℤ):=by
    exact_mod_cast hmul
   linarith only[congrArg (H*·) hmulZ]
  dsimp only[H,JL,eL] at hev_sum ⊢
  linarith only[hev_sum,deriv54 A B j J e Jn en df gPow dPow sites]
 push_cast
 let ySrc:=alphaY (C A.eta) B.num B.den
 have num:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num sites
 have inputs:AlphaTerminalLog6430.NativeInputs A r:=
   ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩
 have levels:H=16 ∨ H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤H:=by
  by_cases up:10≤j
  ·have b:(2:ℕ)^10≤2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear * - level up
  interval_cases j <;> norm_num
 let y:ℤ:=ySrc.natDegree
 let m:=B6444Jet.Mass (A.secondG B) ySrc sites
 have rows:(H=16) ∨
   (H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y) ∨
   (H=32 ∧ 18624≤y) ∨
   (H=64 ∧ y≤2560) ∨
   (H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y) ∨
   (H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y) ∨
   (H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y) ∨
   (H=64 ∧ 14336≤y) ∨
   (H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y) ∨
   (H=128 ∧ 8448≤y) ∨
   (H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y) ∨
   (H=256 ∧ 4096≤y) ∨
   (H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤0+1*y) ∨
   (H=512 ∧ 4096≤y) ∨
   (H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨
   (1024≤H ∧ 4096≤y):=by
  rcases levels with h|h|h|h|h|h|h
  ·exact Or.inl h
  ·have b:= (B6444Jet.caps46 A B j J e Jn en gPow dPow num sites).level32_50 h
   have c:=caps.p32 h
   rw[h]
   clear * - b c y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=B6444Jet.mass64_69 A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=B6444Jet.mass128_69 A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=caps.p256 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=caps.p512 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  have highY:2*H≤y:=by
   have hj:=A.locator_height_le_6422 B bn width j J e gPow dPow
   obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
   have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨ (1024≤H ∧ 4096≤y):=by
   by_cases equal:H=1024
   ·have b:=caps.p1024 equal
    unfold y m ySrc at *
    omega
   have high:=caps.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 rcases rows with hh | ⟨hh,yh,bound68⟩ | ⟨hh,yl⟩ | ⟨hh,yh⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl⟩ | ⟨hh,yl,yh,bound68⟩ | ⟨hh,yl⟩
 ·left
  have hs:H*spatialDegree log ≤ -16:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:48*524288+4*(B.den.natDegree:ℤ)+128≤8*spatialDegree (nativeDeterminantValue p q r)+64*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-39*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+96*((D.n0+D.n1:ℕ):ℤ)-96*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -32:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:3*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤17408+1*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:3*(384*524288+32*(B.den.natDegree:ℤ)+2048)≤3*(44*spatialDegree (nativeDeterminantValue p q r)+544*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-432*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+88*((D.n0+D.n1:ℕ):ℤ)-744*(D.n3:ℤ))+480*(17408+1*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -32:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:144*524288+4*(B.den.natDegree:ℤ)+768≤20*spatialDegree (nativeDeterminantValue p q r)+208*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-219*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+40*((D.n0+D.n1:ℕ):ℤ)-496*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -64:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:232*524288+36*(B.den.natDegree:ℤ)+2560≤28*spatialDegree (nativeDeterminantValue p q r)+328*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))+335*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+56*((D.n0+D.n1:ℕ):ℤ)-640*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -64:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:20*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤0+11*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:20*(384*524288+0*(B.den.natDegree:ℤ)+4096)≤20*(44*spatialDegree (nativeDeterminantValue p q r)+544*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-528*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+88*((D.n0+D.n1:ℕ):ℤ)-768*(D.n3:ℤ))+1168*(0+11*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -64:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:25*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤0+13*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:25*(384*524288+56*(B.den.natDegree:ℤ)+4096)≤25*(44*spatialDegree (nativeDeterminantValue p q r)+544*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-542*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+88*((D.n0+D.n1:ℕ):ℤ)-768*(D.n3:ℤ))+1104*(0+13*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -64:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:255*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤13056+128*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:255*(864*524288+216*(B.den.natDegree:ℤ)+9216)≤255*(96*spatialDegree (nativeDeterminantValue p q r)+1256*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1322*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+192*((D.n0+D.n1:ℕ):ℤ)-1752*(D.n3:ℤ))+1376*(13056+128*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -64:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:720*524288+180*(B.den.natDegree:ℤ)+7680≤80*spatialDegree (nativeDeterminantValue p q r)+1072*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1095*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+160*((D.n0+D.n1:ℕ):ℤ)-1504*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -128:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:5*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤400+2*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:5*(912*524288+132*(B.den.natDegree:ℤ)+19456)≤5*(104*spatialDegree (nativeDeterminantValue p q r)+1320*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1371*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+1392*((D.n0+D.n1:ℕ):ℤ)-1856*(D.n3:ℤ))+1792*(400+2*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -128:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:1824*524288+256*(B.den.natDegree:ℤ)+38912≤208*spatialDegree (nativeDeterminantValue p q r)+2680*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-2780*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+2848*((D.n0+D.n1:ℕ):ℤ)-3744*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -256:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:3*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤0+1*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:3*(816*524288+116*(B.den.natDegree:ℤ)+34816)≤3*(92*spatialDegree (nativeDeterminantValue p q r)+1184*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1227*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+1104*((D.n0+D.n1:ℕ):ℤ)-1656*(D.n3:ℤ))+1496*(0+1*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -256:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:816*524288+116*(B.den.natDegree:ℤ)+34816≤92*spatialDegree (nativeDeterminantValue p q r)+1192*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1227*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+1168*((D.n0+D.n1:ℕ):ℤ)-1672*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -512:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:8*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤0+1*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:8*(768*524288+112*(B.den.natDegree:ℤ)+65536)≤8*(88*spatialDegree (nativeDeterminantValue p q r)+1112*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1124*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+176*((D.n0+D.n1:ℕ):ℤ)-2400*(D.n3:ℤ))+2192*(0+1*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -512:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:864*524288+120*(B.den.natDegree:ℤ)+73728≤100*spatialDegree (nativeDeterminantValue p q r)+1256*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-1258*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+200*((D.n0+D.n1:ℕ):ℤ)-1792*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yh;exact_mod_cast yh
  have hs:H*spatialDegree log ≤ -1024:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have hfee:1*(∑ x∈sites,fee65 (ord x gV) (ord x yV))≤1+0*(ySrc.natDegree:ℤ):=bound68
  unfold ySrc at hfee
  have concl:1*(528*524288+132*(B.den.natDegree:ℤ)+90112)≤1*(60*spatialDegree (nativeDeterminantValue p q r)+768*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-811*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+120*((D.n0+D.n1:ℕ):ℤ)-1080*(D.n3:ℤ))+1472*(1+0*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD,hfee]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
 ·right; right; right; right; right; right; right; right; right; right; right; right; right; right; right
  refine ⟨?_,?_⟩
  ·unfold y ySrc at yl;exact_mod_cast yl
  have hs:H*spatialDegree log ≤ -1024:=by
   have bound:=mul_le_mul_of_nonneg_left hlog_deg hHpos.le
   rw[mul_neg_one] at bound;omega
  have pay:=Finset.sum_le_sum (s:=sites) (fun x hx => (hpoint x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hh)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g,terminal_sum_degree kV sites hsub_k,
    terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log] at pay
  rw[hth_sum,hdG,hdY] at pay
  have concl:432*524288+68*(B.den.natDegree:ℤ)+73728≤48*spatialDegree (nativeDeterminantValue p q r)+632*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))-615*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+96*((D.n0+D.n1:ℕ):ℤ)-904*(D.n3:ℤ):=by
   linarith only[pay,hlow_sum,hc_cap,hbonus,hs,hdK,hdD]
  have out:=Int.cast_le (R:=ℚ).mpr concl
  push_cast at out
  linarith only[out]
