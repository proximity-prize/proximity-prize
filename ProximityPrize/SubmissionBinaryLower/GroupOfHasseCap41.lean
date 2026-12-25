import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option linter.all false

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L Xarg V b z:ℤ}
theorem Point6435.zero43_z (q:Point6435 K r w e v i a H 0 c L Xarg)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=0) (hz:0≤z)
  (hsp:Window6436.low = .special → z=0)
  (h16:H%16=0) (hw:w ≤ r+i) (hn:w<0 → -w≤K)
  (hv3:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost:(K-r+w=0∧0≤ L∧0≤ Xarg∧0≤ V)∨(K-r+w=0∧0≤ L∧0≤ Xarg∧H≤ z) ∨
   (4*(K-r+w)=H ∧ -2*H≤ V)∨(4*(K-r+w)=H∧H≤ z)∨2*H≤4*(K-r+w) ∨
   (4*(K-r+w)= -H ∧ -H≤ Xarg)∨(4*(K-r+w)= -H∧H≤ z)∨4*(K-r+w)≤ -2*H)
  (hV:V=0) :
  0≤411*K+578*r-145*w-422*0-299*e+169*c+60*L+21*Xarg-1171*v+2597*i-1298*b:=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 clear hsp
 rcases cost with h|h|h|h|h|h|h|h<;>first | omega | grind (splits:=12) -ring
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L Xarg V b z:ℤ}
theorem Point6435.far43_z (q:Point6435 K r w e v i a H G c L Xarg)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=1) (hz:0≤z)
  (hG:H≤G) (hw:w ≤ r)
  (hcase:2*G-i ≤ r∨2*G+a≤w+r)
  (hV:V=0) :
  0≤411*K+578*r-145*w-422*G-299*e+169*c+60*L+21*Xarg-1171*v+2597*i-1298*b:=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 rcases hcase with h|h <;>
  linarith only[h,ha,so,hK,hG,hw,hH,hL,hX,hc,he.2,hi,hv.1,hv.2,bi,b0]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L Xarg V b z:ℤ}
theorem Point6435.near43_z (q:Point6435 K r w e v i a H G c L Xarg)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=1) (hz:0≤z)
  (hG:G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c))
  (hkw:K=r-w) (hs3:3*w≤2*r+3*i-4*v) (hv3:v=1 → 2 ≤ r)
  (hL0:0≤L) (hX0 : -H≤Xarg)
  (hN:∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M) ∧
   M-H≤L∧M-2*H≤Xarg∧(4*G-H<M → 4*G≤L)∧(G≠H → -2*H≤V) ∧
   (G=H → ((M≤H ∧ -4*H≤V) ∨
     (M≤2*H∧2*H≤L∧0≤Xarg ∧ -2*H≤V) ∨
     (M≤3*H∧2*H≤L∧H≤Xarg ∧ -2*H≤V) ∨
     (4*H≤L∧3*H≤Xarg∧0≤V))))
  (d1:G=H → 2*H≤L∧(4*H≤L → 6*H≤L))
  (hV:V=0) :
  0≤411*K+578*r-145*w-422*G-299*e+169*c+60*L+21*Xarg-1171*v+2597*i-1298*b:=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩:=hN
 have hre:e+2*v ≤ r:=by clear * - hr he hp hv hi hv3; by_cases q:v=1<;>omega
 have gc:H≤G:=by clear * - hG hH; omega
 rcases hM with hm|hm
 ·linarith only[hm,hML,hMX,ha,hkw,hs3,hc,gc,hH,hi,bi,hv.1,hv.2,hr,he.2]
 rcases hG with h|h|h
 ·have hh:=d1 h
  by_cases large:3*H<M
  ·have hhh:4*H≤L∧3*H≤Xarg:=by
    have:=hV1 h
    clear * - this large hH
    omega
   have growth:=hh.2 hhh.1
   linarith only[hhh.2,growth,ha,hkw,hs3,hc,h,hH,hi,bi,hv.1,hv.2,hr,he.1,hre]
  have rh:2*r+4*i≥H+2*e:=by
   clear * - hm h large range hp he hi
   omega
  linarith only[hm,hML,hMX,hkw,hs3,hc,h,hH,hi,bi,hv.1,hv.2,he.1,rh]
 ·linarith only[hm,hML,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,hre]
 ·by_cases big:4*G-H<M
  ·have hh:=hhi big
   linarith only[hh,hm,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,hre]
  linarith only[big,hm,hML,hMX,hkw,hs3,h.1,h.2,hH,hi,bi,hv.1,hv.2,he.1,he.2]
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {K r w G e v i a H c L Xarg V b z:ℤ}
theorem Point6435.main43_z (q:Point6435 K r w e v i a H G c L Xarg)
  (range:H%16=0) (b0:0≤b) (bi:b ≤ i) (so:4*v-3*i+b≤2*K-w)
  (src:i=1 → e=1) (hz:0≤z)
  (hmc:G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*G≤5*c))
  (hw:r< w) (hwr:w=2*G+a-r) (h2r:w≤2*r+i-4*v)
  (h5:5*w≤4*G+4*r-2*e+5*i+2)
  (hmt:2*H≤ G → -2*H≤V)
  (hmt2:G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w))
  (hmt3:G=3*H → 4*(K-r+w)≤15*H∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ Xarg)∨17*H≤4*(K-r+w))
  (ht:G=H →
    (4*(K-r+w)=0*H∧2*H≤ L ∧ -H≤ Xarg∧0≤ V) ∨
    (4*(K-r+w)=1*H∧0≤ Xarg∧0≤ V) ∨
    (4*(K-r+w)=2*H∧2*H≤ L∧0≤ V) ∨
    (4*(K-r+w)=3*H∧0≤ V) ∨
    (4*(K-r+w)=4*H∧2*H≤ L ∧ -H≤ Xarg∧0≤ V) ∨
    (4*(K-r+w)=5*H∧0≤ Xarg∧0≤ V) ∨
    (4*(K-r+w)=6*H∧2*H≤ L∧0≤ V)∨7*H≤4*(K-r+w))
  (hV:V=0) :
  0≤411*K+578*r-145*w-422*G-299*e+169*c+60*L+21*Xarg-1171*v+2597*i-1298*b:=by
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 let s:=2*K-w+3*i-4*v-b
 let y:=3*r-2*G
 have hs0:0 ≤ s:=by unfold s; linarith only[so]
 have hy:a-i+4*v≤y:=by unfold y; linarith only[h2r,hwr]
 have hy':5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[h5,hwr]
 have py:(y-e)%2=0:=by unfold y; clear * - hp; omega
 have hy3:3*(a-i)+e≤2*y:=by
  clear * - py hy hy' ha hi hv he src
  clear_value y
  by_cases h:i=1
  ·have:=src h
   have av:a=0∨a=1∨a=2∨a=3∨4≤ a:=by omega
   rcases av with av|av|av|av|av<;>omega
  have iz:i=0:=by omega
  omega
 have ext:e+b ≤ s+a+i:=by
  have par:(s-e-a-i-b)%2=0:=by unfold s; clear * - hwr hp; omega
  clear * - par hs0 ha hi hv he b0 bi
  clear_value s
  omega
 have va:v=1 → a=1:=fun h => (hv1 h).1
 have cutY : -759≤363*a+11883*i-2094*v-6555*b-1794*e+1035*y:=by
  clear * - hy hy3 hy' py ha hi hv he b0 bi src va
  clear_value y
  by_cases v1:v=1
  ·have:=va v1
   omega
  have vz:v=0:=by omega
  by_cases i1:i=1
  ·have:=src i1
   omega
  have iz:i=0:=by omega
  have hye:e≤y:=by omega
  have ev:e=0∨e=1:=by omega
  rcases ev with ev | ev<;>omega
 unfold y at cutY
 have cutU:0≤11130*a+50100*i+1950*v-29670*b-8970*e+9270*s:=by
  clear * - hs0 ext ha hi hv he b0 bi src va
  clear_value s
  by_cases iv:i=1
  ·have:=src iv
   omega
  have iz:i=0:=by omega
  omega
 unfold s at cutU
 have cutW:0 ≤ -10008*a+46746*i-21078*v-23364*b-5382*e+9270*y:=by
  clear * - hy hy3 hy' py ha hi hv he b0 bi src va
  clear_value y
  by_cases v1:v=1
  ·have:=va v1
   omega
  have vz:v=0:=by omega
  by_cases i1:i=1
  ·have:=src i1
   omega
  have iz:i=0:=by omega
  have hye:e≤y:=by omega
  have ev:e=0∨e=1:=by omega
  rcases ev with ev | ev<;>omega
 unfold y at cutW
 rcases hmc with h|h|h|h
 ·obtain u|u|u|u|u|u|u|u:=ht h
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutW,hwr,h,u,hH,hL,hX,hc,hz,hH]
  ·linarith only[cutW,hwr,h,u,hH,hL,hX,hc,hz,hH]
 ·have vm:=hmt (by linarith only[h.1,hH])
  obtain u|u|u:=hmt2 h.1
  ·linarith only[cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  ·linarith only[cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  ·linarith only[cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
 ·have vm:=hmt (by linarith only[h.1,hH])
  obtain u|u|u:=hmt3 h.1
  ·linarith only[cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  ·linarith only[cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  ·linarith only[cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
 ·have vm:=hmt (by linarith only[h.1,hH])
  linarith only[cutY,so,hwr,h.1,h.2,vm,hL,hX,hc,hz,hH]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
theorem local_z43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (bc:ℤ) (V:ℤ)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection):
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
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  (G=0→b = -1 → -1≤h) →
  FifthJet.Local .z (G/H) b 0 (Λ/H) V →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Local .z (G/H) b ν (Λ/H) V) →
  0≤411*K+578*r-145*w-422*G-299*e+169*c+60*Λ+21*(H*h)-1171*v+2597*δ-1298*bc:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp lp hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 have h16m:H%16=0:=Int.emod_eq_zero_of_dvd h16
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   omega
  exact (wall1_caseB_lt pr hgp (by omega)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.leading_nonneg,hK,hs,
   fun h=> ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=> by
    rcases he with h'|h'
    ·omega
    rw[h'];exact he1 h h',
   by unfold r e;omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 have vl:=lower37 hH lp
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q lp ⊢
  have zz:=costZero37 H b Λ h _ (K-r+w) V .z hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=by omega
  exact q.zero43_z h16m bc0 bci so' src0 hz (by intro h;cases h) mod16 hw hn hv3 zz vl
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 have hgh:H≤G:=by omega
 have hm:=charge37 hH hGdiv hc hgh
 have he':=src gp
 have far:w≤ r→(2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤411*K+578*r-145*w-422*G-299*e+169*c+60*Λ+21*(H*h)-1171*v+2597*δ-1298*bc:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact q.far43_z h16m bc0 bci so' he' hz hgh hw ca vl
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (by omega)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,lnear⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨by omega,hs'.2⟩)
   ·exact .inr (.inr ⟨by omega,by omega⟩)
  have nw:=costNear37 hH hGdiv hg lnear hb0 hν hwit hΛ hx hx4
  exact q.near43_z h16m bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (fun hq=> ⟨(zlog37 hH lnear hq).1 hhL,(zlog37 hH lnear hq).2⟩) vl
 by_cases hw:w≤r
 ·exact far hw (Or.inr (by omega))
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by omega) (by omega)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=by omega
  have ht0:0≤K-r+w:=by omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have m2:2*H≤ G → -2*H≤H*V:=multiLower37 hH lp
  exact q.main43_z h16m bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _=> tm.1) (fun _=> tm.2)
    (fun hq=> costMain37_z hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
 have:=bad.2.2.2.2.2.1
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem hasseD_degree_cap41 (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=hasseD_pow_locator_identity M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  have hden:ℓ*E.natDegree≤source.natDegree:=by rw[hℓ,mul_assoc];exact lower
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←hl1,mul_assoc] at htot
 exact htot
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem second_ratio_hasseD_cap41 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
  rw[subDomPoly_21] at h
  exact h
 have hcap:=hasseD_degree_cap41 Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,← sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
