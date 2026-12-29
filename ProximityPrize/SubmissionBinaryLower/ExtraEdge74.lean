import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl


private structure E where
 i:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 g:ℤ
 a:ℤ
 u:ℤ
 x:ℤ
 d:ℤ
 f:ℤ
 q:ℤ
private structure VC where
 c0:Nat
 c1:Nat
 i0:Nat
 i1:Nat
 v0:Nat
 v1:Nat
 k0:Nat
 k1:Nat
 r0:Nat
 r1:Nat
 e0:Nat
 e1:Nat
 w0:Nat
 w1:Nat
 g0:Nat
 g1:Nat
 a0:Nat
 a1:Nat
 u0:Nat
 u1:Nat
 x0:Nat
 x1:Nat
 d0:Nat
 d1:Nat
 f0:Nat
 f1:Nat
 q0:Nat
 q1:Nat
private def z:VC:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
private def VC.neg(u:VC):VC:=⟨u.c1,u.c0,u.i1,u.i0,u.v1,u.v0,u.k1,u.k0,u.r1,u.r0,u.e1,u.e0,u.w1,u.w0,u.g1,u.g0,u.a1,u.a0,u.u1,u.u0,u.x1,u.x0,u.d1,u.d0,u.f1,u.f0,u.q1,u.q0⟩
private def VC.sub1(u:VC):VC:=⟨u.c0,Nat.add u.c1 1,u.i0,u.i1,u.v0,u.v1,u.k0,u.k1,u.r0,u.r1,u.e0,u.e1,u.w0,u.w1,u.g0,u.g1,u.a0,u.a1,u.u0,u.u1,u.x0,u.x1,u.d0,u.d1,u.f0,u.f1,u.q0,u.q1⟩
private def mkCut(neg v b:Nat):VC:=
 let bp:=if Nat.beq neg 0 then 0 else b;let bn:=if Nat.beq neg 0 then b else 0
 match v with
 | 1 => {z with c0:=bp,c1:=bn,i0:=1} | 2 => {z with c0:=bp,c1:=bn,v0:=1} | 3 => {z with c0:=bp,c1:=bn,k0:=1}
 | 4 => {z with c0:=bp,c1:=bn,r0:=1} | 5 => {z with c0:=bp,c1:=bn,e0:=1} | 6 => {z with c0:=bp,c1:=bn,w0:=1}
 | 7 => {z with c0:=bp,c1:=bn,g0:=1} | 8 => {z with c0:=bp,c1:=bn,a0:=1} | 9 => {z with c0:=bp,c1:=bn,u0:=1}
 | 10 => {z with c0:=bp,c1:=bn,x0:=1} | 11 => {z with c0:=bp,c1:=bn,d0:=1} | 12 => {z with c0:=bp,c1:=bn,f0:=1}
 | 13 => {z with c0:=bp,c1:=bn,q0:=1} | _ => z
private def VC.am:VC→VC→Nat→VC
 | ⟨c0,c1,i0,i1,v0,v1,k0,k1,r0,r1,e0,e1,w0,w1,g0,g1,a0,a1,u0,u1,x0,x1,d0,d1,f0,f1,q0,q1⟩, ⟨c0',c1',i0',i1',v0',v1',k0',k1',r0',r1',e0',e1',w0',w1',g0',g1',a0',a1',u0',u1',x0',x1',d0',d1',f0',f1',q0',q1'⟩, m => ⟨Nat.add c0 (Nat.mul m c0'),Nat.add c1 (Nat.mul m c1'),Nat.add i0 (Nat.mul m i0'),Nat.add i1 (Nat.mul m i1'),Nat.add v0 (Nat.mul m v0'),Nat.add v1 (Nat.mul m v1'),Nat.add k0 (Nat.mul m k0'),Nat.add k1 (Nat.mul m k1'),Nat.add r0 (Nat.mul m r0'),Nat.add r1 (Nat.mul m r1'),Nat.add e0 (Nat.mul m e0'),Nat.add e1 (Nat.mul m e1'),Nat.add w0 (Nat.mul m w0'),Nat.add w1 (Nat.mul m w1'),Nat.add g0 (Nat.mul m g0'),Nat.add g1 (Nat.mul m g1'),Nat.add a0 (Nat.mul m a0'),Nat.add a1 (Nat.mul m a1'),Nat.add u0 (Nat.mul m u0'),Nat.add u1 (Nat.mul m u1'),Nat.add x0 (Nat.mul m x0'),Nat.add x1 (Nat.mul m x1'),Nat.add d0 (Nat.mul m d0'),Nat.add d1 (Nat.mul m d1'),Nat.add f0 (Nat.mul m f0'),Nat.add f1 (Nat.mul m f1'),Nat.add q0 (Nat.mul m q0'),Nat.add q1 (Nat.mul m q1')⟩
private def eqN(a b c d:Nat):Bool:=Nat.beq (Nat.add a d) (Nat.add b c)
private def leN(a b c d:Nat):Bool:=Nat.ble (Nat.add a d) (Nat.add b c)
private def VC.okG(W:Nat):VC→VC→Bool
 | ⟨c0,c1,i0,i1,v0,v1,k0,k1,r0,r1,e0,e1,w0,w1,g0,g1,a0,a1,u0,u1,x0,x1,d0,d1,f0,f1,q0,q1⟩, ⟨c0',c1',i0',i1',v0',v1',k0',k1',r0',r1',e0',e1',w0',w1',g0',g1',a0',a1',u0',u1',x0',x1',d0',d1',f0',f1',q0',q1'⟩ => (if Nat.beq W 0 then Nat.ble (Nat.add c0 1) c1 else leN c0 c1 (Nat.mul W c0') (Nat.mul W c1'))&&eqN i0 i1 (Nat.mul W i0') (Nat.mul W i1')&&eqN v0 v1 (Nat.mul W v0') (Nat.mul W v1')&&eqN k0 k1 (Nat.mul W k0') (Nat.mul W k1')&&eqN r0 r1 (Nat.mul W r0') (Nat.mul W r1')&&eqN e0 e1 (Nat.mul W e0') (Nat.mul W e1')&&eqN w0 w1 (Nat.mul W w0') (Nat.mul W w1')&&eqN g0 g1 (Nat.mul W g0') (Nat.mul W g1')&&eqN a0 a1 (Nat.mul W a0') (Nat.mul W a1')&&eqN u0 u1 (Nat.mul W u0') (Nat.mul W u1')&&eqN x0 x1 (Nat.mul W x0') (Nat.mul W x1')&&eqN d0 d1 (Nat.mul W d0') (Nat.mul W d1')&&eqN f0 f1 (Nat.mul W f0') (Nat.mul W f1')&&eqN q0 q1 (Nat.mul W q0') (Nat.mul W q1')
private def getVC:List VC→Nat→VC
 | [], _ => z | u::_, 0 => u | _::us, n+1 => getVC us n
private def getD:List (List (List VC))→Nat→List (List VC)
 | [], _ => [] | u::_, 0 => u | _::us, n+1 => getD us n
private def rdP(ctx:List VC):Nat→Nat→VC→VC×Nat
 | 0, p, acc => (acc,p)
 | k+1, p, acc =>
  let w:=Nat.land p 134217727;let idx:=Nat.land w 31;let t:=Nat.land (Nat.shiftRight w 5) 3;let v:=Nat.shiftRight w 7
  if Nat.beq t 0 then rdP ctx k (Nat.shiftRight p 10) (acc.am (getVC ctx idx) (Nat.add 1 (Nat.land v 7)))
  else if Nat.beq t 1 then rdP ctx k (Nat.shiftRight p 14) (acc.am (getVC ctx idx) (Nat.land v 127))
  else if Nat.beq t 2 then rdP ctx k (Nat.shiftRight p 18) (acc.am (getVC ctx idx) (Nat.land v 2047))
  else rdP ctx k (Nat.shiftRight p 27) (acc.am (getVC ctx idx) (Nat.land v 1048575))
private def runB(step:List VC→Nat→Option Nat):List (List VC)→Nat→Option Nat
 | [], p => some p
 | br::bs, p => match step br p with | none => none | some p2 => runB step bs p2
private def run:Nat→List VC→List (List (List VC))→VC→Nat→Option Nat
 | 0, _, _, _, _ => none
 | f+1, ctx, ds, g, p =>
  let w:=Nat.land p 1048575;let t:=Nat.land w 3
  if Nat.beq t 0 then
   let r:=rdP ctx (Nat.land (Nat.shiftRight w 2) 15) (Nat.shiftRight p 6) z
   if r.1.okG 1 g then some r.2 else none
  else if Nat.beq t 1 then
   let r:=rdP ctx (Nat.land (Nat.shiftRight w 2) 15) (Nat.shiftRight p 6) z
   if r.1.okG 0 g then some r.2 else none
  else if Nat.beq t 2 then
   let d:=Nat.land (Nat.shiftRight w 2) 7
   if Nat.blt d ds.length then runB (fun br p'=>run f (br++ctx) ds g p') (getD ds d) (Nat.shiftRight p 5) else none
  else if Nat.beq (Nat.land (Nat.shiftRight w 2) 1) 0 then
   let W:=Nat.land (Nat.shiftRight w 3) 63
   let r:=rdP ctx (Nat.land (Nat.shiftRight w 9) 15) (Nat.shiftRight p 13) z
   if r.1.okG W g then some r.2 else none
  else
   let u:=mkCut (Nat.land (Nat.shiftRight w 3) 1) (Nat.land (Nat.shiftRight w 4) 15) (Nat.land (Nat.shiftRight w 8) 4095)
   match run f (u.neg::ctx) ds g (Nat.shiftRight p 20) with
   | none => none | some p3 => run f (u.sub1::ctx) ds g p3
private def VC.ev(u:VC)(s:E):ℤ:=((u.c0:ℤ)-u.c1)+((u.i0:ℤ)-u.i1)*s.i+((u.v0:ℤ)-u.v1)*s.v+((u.k0:ℤ)-u.k1)*s.k+((u.r0:ℤ)-u.r1)*s.r+((u.e0:ℤ)-u.e1)*s.e+((u.w0:ℤ)-u.w1)*s.w+((u.g0:ℤ)-u.g1)*s.g+((u.a0:ℤ)-u.a1)*s.a+((u.u0:ℤ)-u.u1)*s.u+((u.x0:ℤ)-u.x1)*s.x+((u.d0:ℤ)-u.d1)*s.d+((u.f0:ℤ)-u.f1)*s.f+((u.q0:ℤ)-u.q1)*s.q
private lemma ev_z(s:E):z.ev s=0:=by simp[z,VC.ev]
private lemma ev_am(u u':VC)(m:Nat)(s:E):(u.am u' m).ev s=u.ev s+(m:ℤ)*u'.ev s:=by
 cases u;cases u';simp only[VC.am,VC.ev,Nat.add_eq,Nat.mul_eq];push_cast;ring
private lemma ev_neg(u:VC)(s:E):u.neg.ev s=-u.ev s:=by simp only[VC.neg,VC.ev];ring
private lemma ev_sub1(u:VC)(s:E):u.sub1.ev s=u.ev s-1:=by simp only[VC.sub1,VC.ev,Nat.add_eq];push_cast;ring
private lemma _ez{a b c d:Nat}(h:eqN a b c d=true):(a:ℤ)-b=(c:ℤ)-d:=by simp only[eqN,Nat.beq_eq,Nat.add_eq] at h;omega
private lemma _lz{a b c d:Nat}(h:leN a b c d=true):(a:ℤ)-b≤(c:ℤ)-d:=by simp only[leN,Nat.ble_eq,Nat.add_eq] at h;omega
private lemma okG_ok{W:Nat}{u g:VC}{s:E}(hu:0≤u.ev s)(hok:u.okG W g=true):0≤g.ev s:=by
 rcases u with ⟨c0,c1,i0,i1,v0,v1,k0,k1,r0,r1,e0,e1,w0,w1,g0,g1,a0,a1,u0,u1,x0,x1,d0,d1,f0,f1,q0,q1⟩;rcases g with ⟨c0',c1',i0',i1',v0',v1',k0',k1',r0',r1',e0',e1',w0',w1',g0',g1',a0',a1',u0',u1',x0',x1',d0',d1',f0',f1',q0',q1'⟩;simp only[VC.okG,Bool.and_eq_true] at hok
 rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hi⟩,hv⟩,hk⟩,hr⟩,he⟩,hw⟩,hg⟩,ha⟩,hcc⟩,hx⟩,hD⟩,hf⟩,hq⟩
 have ei:=_ez hi;have ev':=_ez hv;have ek:=_ez hk;have er:=_ez hr;have ee:=_ez he;have ew:=_ez hw
 have eg:=_ez hg;have ea:=_ez ha;have ecc:=_ez hcc;have ex:=_ez hx;have eD:=_ez hD;have ef:=_ez hf;have eq':=_ez hq
 simp only[Nat.mul_eq] at ei ev' ek er ee ew eg ea ecc ex eD ef eq'
 push_cast at ei ev' ek er ee ew eg ea ecc ex eD ef eq'
 have heq:(W:ℤ)*VC.ev ⟨c0',c1',i0',i1',v0',v1',k0',k1',r0',r1',e0',e1',w0',w1',g0',g1',a0',a1',u0',u1',x0',x1',d0',d1',f0',f1',q0',q1'⟩ s-VC.ev ⟨c0,c1,i0,i1,v0,v1,k0,k1,r0,r1,e0,e1,w0,w1,g0,g1,a0,a1,u0,u1,x0,x1,d0,d1,f0,f1,q0,q1⟩ s=((W:ℤ)*c0'-(W:ℤ)*c1')-((c0:ℤ)-c1):=by
  simp only[VC.ev];linear_combination -s.i*ei-s.v*ev'-s.k*ek-s.r*er-s.e*ee-s.w*ew-s.g*eg-s.a*ea-s.u*ecc-s.x*ex-s.d*eD-s.f*ef-s.q*eq'
 cases W with
 | zero => have h0:Nat.beq 0 0=true:=rfl;rw[h0] at hc;simp only[↓reduceIte,Nat.ble_eq,Nat.add_eq] at hc;simp only[CharP.cast_eq_zero,zero_mul,sub_self,zero_sub] at heq;omega
 | succ W' =>
   have h1:Nat.beq (W'+1) 0=false:=rfl;rw[h1] at hc;simp only[Bool.false_eq_true,↓reduceIte] at hc
   have ec:=_lz hc;simp only[Nat.mul_eq] at ec;push_cast at ec
   have hm:0≤((W'+1:Nat):ℤ)*VC.ev ⟨c0',c1',i0',i1',v0',v1',k0',k1',r0',r1',e0',e1',w0',w1',g0',g1',a0',a1',u0',u1',x0',x1',d0',d1',f0',f1',q0',q1'⟩ s:=by push_cast at heq ec ⊢;linarith only[hu,ec,heq]
   nlinarith only[hm,show (0:ℤ)<(W'+1:Nat) by positivity]
private lemma gVC_ok{ctx:List VC}{s:E}(h:∀ u∈ctx,0≤u.ev s)(n:Nat):0≤(getVC ctx n).ev s:=by
 induction ctx generalizing n with | nil => simp[getVC,ev_z] | cons u us ih => cases n with | zero => exact h u (by simp) | succ n' => exact ih (fun x hx=>h x (by simp[hx])) n'
private lemma rdP_ok{ctx:List VC}{s:E}(h:∀ u∈ctx,0≤u.ev s)(n p:Nat)(acc:VC)(ha:0≤acc.ev s):0≤(rdP ctx n p acc).1.ev s:=by
 induction n generalizing p acc with | zero => exact ha | succ k ih => simp only[rdP];split_ifs <;> (apply ih;rw[ev_am];exact add_nonneg ha (mul_nonneg (Int.natCast_nonneg _) (gVC_ok h _)))
private lemma gD_ok{ds:List (List (List VC))}{s:E}(h:∀ d∈ds,∃ b∈d,∀ u∈b,0≤u.ev s){idx:Nat}(hl:idx<ds.length):∃ b∈getD ds idx,∀ u∈b,0≤u.ev s:=by
 induction ds generalizing idx with | nil => cases hl | cons d ds' ih => cases idx with | zero => exact h d (by simp) | succ idx' => exact ih (fun x hx=>h x (by simp[hx])) (Nat.lt_of_succ_lt_succ hl)
private lemma runB_ok{step:List VC→Nat→Option Nat}{bs:List (List VC)}{s:E}{p:Nat}{P:Prop}
 (hstep:∀ br p', (step br p').isSome=true→(∀ u∈br,0≤u.ev s)→P)
 (hex:∃ b∈bs,∀ u∈b,0≤u.ev s)(hok:(runB step bs p).isSome=true):P:=by
 induction bs generalizing p with
 | nil => rcases hex with ⟨_,hm,_⟩;cases hm
 | cons br bs' ih =>
  simp only[runB] at hok;rcases hex with ⟨b0,hb0,hb0ok⟩
  cases h0:step br p with
  | none => rw[h0] at hok;cases hok
  | some p2 =>
   rw[h0] at hok
   rcases List.mem_cons.mp hb0 with rfl|hb0'
   ·exact hstep b0 p (by rw[h0];rfl) hb0ok
   ·exact ih ⟨b0,hb0',hb0ok⟩ hok
private theorem run_ok(f:Nat){ctx:List VC}{ds:List (List (List VC))}{g:VC}{s:E}{p:Nat}
 (hctx:∀ u∈ctx,0≤u.ev s)(hds:∀ d∈ds,∃ b∈d,∀ u∈b,0≤u.ev s)(hok:(run f ctx ds g p).isSome=true):0≤g.ev s:=by
 induction f generalizing ctx p with
 | zero => cases hok
 | succ f ih =>
  simp only[run] at hok
  split_ifs at hok with h0 h1 h2 h3 h4 h5 h6 h7
  ·exact okG_ok (rdP_ok hctx _ _ z (by rw[ev_z])) h1
  ·cases hok
  ·exact okG_ok (rdP_ok hctx _ _ z (by rw[ev_z])) h3
  ·cases hok
  ·exact runB_ok (fun br p' hp' hbr=>ih (fun u hu=>(List.mem_append.mp hu).elim (hbr u) (hctx u)) hp') (gD_ok hds (Nat.blt_eq.mp h5)) hok
  ·cases hok
  ·exact okG_ok (rdP_ok hctx _ _ z (by rw[ev_z])) h7
  ·cases hok
  ·generalize hu:mkCut (Nat.land (Nat.shiftRight (Nat.land p 1048575) 3) 1) (Nat.land (Nat.shiftRight (Nat.land p 1048575) 4) 15) (Nat.land (Nat.shiftRight (Nat.land p 1048575) 8) 4095)=u at hok
   cases hr:run f (u.neg::ctx) ds g (Nat.shiftRight p 20) with
   | none => rw[hr] at hok;cases hok
   | some p3 =>
    rw[hr] at hok
    rcases le_or_gt (u.ev s) 0 with hle|hgt
    ·have hu1:0≤u.neg.ev s:=by rw[ev_neg];omega
     exact ih (fun w hw=>(List.mem_cons.mp hw).elim (fun he=>he▸hu1) (hctx w)) (by rw[hr];rfl)
    ·have hu2:0≤u.sub1.ev s:=by rw[ev_sub1];omega
     exact ih (fun w hw=>(List.mem_cons.mp hw).elim (fun he=>he▸hu2) (hctx w)) hok
private lemma _m0{α}{a:α}{l}:a∈a::l:=.head _
private lemma _m1{α}{a b:α}{l}:a∈b::a::l:=.tail _ (.head _)
private lemma _m2{α}{a b c:α}{l}:a∈b::c::a::l:=.tail _ (.tail _ (.head _))
private lemma _m3{α}{a b c d:α}{l}:a∈b::c::d::a::l:=.tail _ (.tail _ (.tail _ (.head _)))
private lemma _d1{u:VC}{bs:List (List VC)}{s:E}(hm:[u]∈bs)(hu:0≤u.ev s):∃ b∈bs,∀ x∈b,0≤x.ev s:=⟨[u],hm,fun _ hx=>by simp at hx;subst hx;exact hu⟩
private lemma _d2{u1 u2:VC}{bs:List (List VC)}{s:E}(hm:[u1,u2]∈bs)(h1:0≤u1.ev s)(h2:0≤u2.ev s):∃ b∈bs,∀ x∈b,0≤x.ev s:=⟨[u1,u2],hm,fun _ hx=>by simp at hx;rcases hx with rfl|rfl;exact h1;exact h2⟩

private def mkCore (h p:Nat):List VC:=[{z with i0:=1},{z with v0:=1},{z with c0:=1,i1:=1,v1:=1},{z with e0:=1},{z with c0:=1,e1:=1},{z with r0:=1},{z with i0:=1,k0:=1},{z with i0:=3,v1:=4,k0:=2,w1:=1},{z with a0:=1},{z with u0:=1},{z with x0:=1},{z with c0:=h,d0:=1},{z with r0:=1,e1:=1,q1:=2},{z with r1:=1,e0:=1,q0:=2}]++(if Nat.beq p 0 then [] else [{z with f0:=1},{z with c0:=34,i0:=31,k1:=8,w0:=4,f0:=1}])
private def mkC0 (h:Nat):List VC:=[{z with g0:=1},{z with g1:=1},{z with i0:=1,r0:=1,w1:=1}]
private def mkD0 (h:Nat):List (List (List VC)):=[[[{z with w0:=1}],[{z with k0:=1,w0:=1}]],[[{z with v1:=1}],[{z with c1:=2,r0:=1},{z with w1:=1}]],[[{z with c1:=2,r0:=1}],[{z with r1:=1}],[{z with c1:=2,w0:=1}],[{z with w1:=1}]],[[{z with d0:=1}],[{z with c1:=h,k1:=1,r0:=1,w1:=1}],[{z with c1:=3*h,k0:=1,r1:=1,w0:=1}],[{z with c1:=4*h,x0:=1}]],[[{z with c1:=h,k1:=1,r0:=1,w1:=1}],[{z with c1:=h,k0:=1,r1:=1,w0:=1}],[{z with k0:=1,r1:=1,w0:=1},{z with k1:=1,r0:=1,w1:=1}]],[[{z with d0:=1}],[{z with c1:=h,k1:=1,r0:=1,w1:=1}],[{z with c1:=h,k0:=1,r1:=1,w0:=1}]]]
private def mkC1 (h:Nat):List VC:=[{z with c1:=4*h,g0:=1},{z with v1:=1,e0:=1},{z with c0:=4*h,g1:=1,u0:=1},{z with r0:=1,g1:=1},{z with i0:=1,r0:=2,w1:=1}]
private def mkC2 (h:Nat):List VC:=[{z with c1:=4*h,g0:=1},{z with v1:=1,e0:=1},{z with c0:=4*h,g1:=1,u0:=1},{z with k0:=1,r1:=1,w0:=1},{z with k1:=1,r0:=1,w1:=1},{z with i0:=1,r0:=1,g1:=1,d0:=1},{z with d0:=1}]
private def mkD2 (h:Nat):List (List (List VC)):=[[[{z with c1:=8*h,g0:=1}],[{z with c0:=4*h,g1:=1}]],[[{z with c1:=12*h,g0:=1}],[{z with c0:=4*h,g1:=1}],[{z with g1:=1,u0:=1}]],[[{z with g1:=1,d0:=1}],[{z with c1:=h,i0:=1,r0:=1}]],[[{z with v1:=1}],[{z with c1:=2,r0:=1}]],[[{z with c1:=8*h,g0:=1}],[{z with c1:=6*h,d0:=1}],[{z with c0:=3*h,r0:=1,w0:=1,g1:=2,a1:=1}],[{z with c0:=6*h,i0:=1,r0:=1,g1:=2}]]]
private def mkC3 (h:Nat):List VC:=[{z with c1:=4*h,g0:=1},{z with v1:=1,e0:=1},{z with c0:=4*h,g1:=1,u0:=1},{z with r0:=1,w0:=1,g1:=2,a1:=1},{z with r1:=1,w1:=1,g0:=2,a0:=1},{z with i0:=1,v1:=4,r0:=2,w1:=1},{z with c0:=2,i0:=5,r0:=4,e1:=2,w1:=5,g0:=4}]
private def mkD3 (h:Nat):List (List (List VC)):=[[[{z with c1:=8*h,g0:=1}],[{z with c0:=4*h,g1:=1}]],[[{z with c1:=8*h,g0:=1}],[{z with d0:=1}],[{z with c0:=5*h,k1:=1,r0:=1,w1:=1}],[{z with c1:=9*h,k0:=1,r1:=1,w0:=1}]],[[{z with c1:=8*h,g0:=1}],[{z with d0:=1}],[{z with c0:=h,k1:=1,r0:=1,w1:=1}],[{z with c1:=5*h,k0:=1,r1:=1,w0:=1}]]]
private lemma mkCore_ok(h p:Nat){i v k r e w gv a cc x D f:ℤ}(fc:EdgeCore70 i v k r e w gv a cc x D (h:ℤ))(hpos:0≤f)(hfl:8*k-4*w-34-31*i≤f):∀ u∈mkCore h p,0≤u.ev ⟨i,v,k,r,e,w,gv,a,cc,x,D,f,(r-e)/2⟩:=by
 intro u hu;have ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,⟨t12a,t12b⟩⟩:=fc;simp only[mkCore,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hu
 rcases hu with h1|h2
 ·rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
 ·split_ifs at h2 with hp0;·cases h2
  simp only[List.mem_cons,List.not_mem_nil,or_false] at h2;rcases h2 with rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
private lemma mkC0_ok(h:Nat){s:E}(fc:EdgeCase070 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ u∈mkC0 h,0≤u.ev s:=by
 intro u hu;simp only[mkC0,List.mem_cons,List.not_mem_nil,or_false] at hu;obtain ⟨⟨t13a,t13b⟩,t14,_,_,_,_,_,_,_,_⟩:=fc;rcases hu with rfl|rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
private lemma mkD0_ok(h:Nat){s:E}(fc:EdgeCase070 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ d∈mkD0 h,∃ b∈d,∀ u∈b,0≤u.ev s:=by
 intro d hd;simp only[mkD0,List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
 ·rcases fc.t15 with h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t16 with h1|⟨h1,h2⟩
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d2 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega)) (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t19 with h1|h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m3 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t20 with h1|h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m3 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t21 with h1|h1|⟨h1,h2⟩
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d2 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega)) (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t22 with h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
private lemma mkC1_ok(h:Nat){s:E}(fc:EdgeCase170 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ u∈mkC1 h,0≤u.ev s:=by
 intro u hu;simp only[mkC1,List.mem_cons,List.not_mem_nil,or_false] at hu;obtain ⟨t13,t14,_,t16,_,_,_,_,_,_,_,t24,_,_,_,t28⟩:=fc;rcases hu with rfl|rfl|rfl|rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
private lemma mkC2_ok(h:Nat){s:E}(fc:EdgeCase270 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ u∈mkC2 h,0≤u.ev s:=by
 intro u hu;simp only[mkC2,List.mem_cons,List.not_mem_nil,or_false] at hu;obtain ⟨t13,t14,_,t16,_,_,_,_,_,_,_,⟨t24a,t24b⟩,t25,_,_,t28,_,_⟩:=fc;rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
private lemma mkD2_ok(h:Nat){s:E}(fc:EdgeCase270 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ d∈mkD2 h,∃ b∈d,∀ u∈b,0≤u.ev s:=by
 intro d hd;simp only[mkD2,List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl|rfl|rfl
 ·rcases fc.t15 with h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t17 with h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t26 with h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t27 with h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t30 with h1|h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m3 (by (dsimp only[z,VC.ev];(try push_cast);omega))
private lemma mkC3_ok(h:Nat){s:E}(fc:EdgeCase370 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ u∈mkC3 h,0≤u.ev s:=by
 intro u hu;simp only[mkC3,List.mem_cons,List.not_mem_nil,or_false] at hu;obtain ⟨t13,t14,_,t16,_,_,_,_,_,_,_,⟨t24a,t24b⟩,t25,t26,_⟩:=fc;rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only[z,VC.ev];(try push_cast);omega)
private lemma mkD3_ok(h:Nat){s:E}(fc:EdgeCase370 s.i s.v s.k s.r s.e s.w s.g s.a s.u s.x s.d (h:ℤ)):∀ d∈mkD3 h,∃ b∈d,∀ u∈b,0≤u.ev s:=by
 intro d hd;simp only[mkD3,List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl
 ·rcases fc.t15 with h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t18 with h1|h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m3 (by (dsimp only[z,VC.ev];(try push_cast);omega))
 ·rcases fc.t23 with h1|h1|h1|h1
  ·exact _d1 _m0 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m1 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m2 (by (dsimp only[z,VC.ev];(try push_cast);omega))
  ·exact _d1 _m3 (by (dsimp only[z,VC.ev];(try push_cast);omega))

private def mkG(q:EdgeRate70)(p:Nat)(pg:Bool):VC:=
 let sp(n:ℤ):Nat×Nat:=match n with | .ofNat m => (m,0) | .negSucc m => (0,m+1)
 let em:=if pg then q.e+q.m else q.e
 ⟨0,0,(sp q.i).1,(sp q.i).2,(sp q.v).1,(sp q.v).2,(sp q.k).1,(sp q.k).2,(sp q.r).1,(sp q.r).2,(sp em).1,(sp em).2,0,0,(sp q.g).1,(sp q.g).2,0,0,(sp q.c).1,(sp q.c).2,(sp q.x).1,(sp q.x).2,(sp q.d).1,(sp q.d).2,p,0,0,0⟩
private lemma _spz(n:ℤ):((match n with | .ofNat m => (m,0) | .negSucc m => (0,m+1)).1:ℤ)-(match n with | .ofNat m => (m,0) | .negSucc m => (0,m+1)).2=n:=by cases n <;> simp only[Int.ofNat_eq_coe,Int.negSucc_eq] <;> omega
private lemma mkG_ev(q:EdgeRate70)(p:Nat)(pg:Bool)(s:E)(hg:(pg=true→0<s.g)∧(pg=false→¬0<s.g)):(mkG q p pg).ev s=q.value s.i s.v s.k s.r s.e s.g s.u s.x s.d+(p:ℤ)*s.f:=by
 simp only[mkG,VC.ev,EdgeRate70.value];repeat rw[_spz]
 cases pg
 ·simp only[Bool.false_eq_true,↓reduceIte,if_neg (hg.2 rfl)];ring
 ·simp only[↓reduceIte,if_pos (hg.1 rfl)];ring
private lemma _g72{q:EdgeRate70}(p hN:Nat){h:ℤ}(hh:h=(hN:ℤ))(hb:0<hN∧4*(p:ℤ)≤q.r∧0≤q.d∧0≤q.x∧0≤q.c)(g0 g1:VC)(hg0:g0=mkG q p false)(hg1:g1=mkG q p true)(p0 p1 p2 p3:Nat)
 (ok0:(run 16 (mkCore hN p++mkC0 hN) (mkD0 hN) g0 p0).isSome=true)
 (ok1:(run 16 (mkCore hN p++mkC1 hN) [] g1 p1).isSome=true)
 (ok2:(run 16 (mkCore hN p++mkC2 hN) (mkD2 hN) g1 p2).isSome=true)
 (ok3:(run 16 (mkCore hN p++mkC3 hN) (mkD3 hN) g1 p3).isSome=true):q.Good72 (p:ℤ) h:=by
 subst hh;obtain ⟨_,h1,h3,h4,h5⟩:=hb;refine ⟨h1,Int.natCast_nonneg p,h3,h4,h5,?_⟩
 intro i v k r e w gv a cc x D fact f pos fl
 let s:E:=⟨i,v,k,r,e,w,gv,a,cc,x,D,f,(r-e)/2⟩
 have hcore:∀ u∈mkCore hN p,0≤u.ev s:=mkCore_ok hN p fact.1 pos fl
 rcases fact.2 with c0|c1|c2|c3
 ·have hng:¬0<s.g:=by have:=c0.t13;dsimp[s];omega
  rw[←mkG_ev q p false s ⟨fun h=>Bool.noConfusion h,fun _=>hng⟩,←hg0]
  exact run_ok 16 (fun u hu=>(List.mem_append.mp hu).elim (hcore u) (mkC0_ok hN c0 u)) (mkD0_ok hN c0) ok0
 ·have hpg:0<s.g:=by have:=c1.t13;dsimp[s];omega
  rw[←mkG_ev q p true s ⟨fun _=>hpg,fun h=>Bool.noConfusion h⟩,←hg1]
  exact run_ok 16 (fun u hu=>(List.mem_append.mp hu).elim (hcore u) (mkC1_ok hN c1 u)) (fun _ h=>by cases h) ok1
 ·have hpg:0<s.g:=by have:=c2.t13;dsimp[s];omega
  rw[←mkG_ev q p true s ⟨fun _=>hpg,fun h=>Bool.noConfusion h⟩,←hg1]
  exact run_ok 16 (fun u hu=>(List.mem_append.mp hu).elim (hcore u) (mkC2_ok hN c2 u)) (mkD2_ok hN c2) ok2
 ·have hpg:0<s.g:=by have:=c3.t13;dsimp[s];omega
  rw[←mkG_ev q p true s ⟨fun _=>hpg,fun h=>Bool.noConfusion h⟩,←hg1]
  exact run_ok 16 (fun u hu=>(List.mem_append.mp hu).elim (hcore u) (mkC3_ok hN c3 u)) (mkD3_ok hN c3) ok3

private lemma _dom72 {q1 q2 : EdgeRate70} {h : ℤ} (h0 : q1.Good72 0 h)
 (hk : q1.k = q2.k) (hr : q1.r = q2.r) (hg : q1.g = q2.g) (hd : q1.d = q2.d)
 (hi : q1.i ≤ q2.i) (hv : q1.v ≤ q2.v) (he : q1.e ≤ q2.e) (hem : q1.e + q1.m ≤ q2.e + q2.m) (hc : q1.c ≤ q2.c) (hx : q1.x ≤ q2.x) :
 q2.Good72 0 h := by
 refine ⟨by rw[←hr];exact h0.1,le_rfl,by rw[←hd];exact h0.2.2.1,h0.2.2.2.1.trans hx,h0.2.2.2.2.1.trans hc,?_⟩
 intro i v k r e w g a c x D fact f pos fl
 have hb:=h0.2.2.2.2.2 fact f pos fl
 have bi:=fact.1.t0;have bv:=fact.1.t1;have be:=fact.1.t3;have bc:=fact.1.t9;have bx:=fact.1.t10
 simp only[EdgeRate70.value,zero_mul,add_zero] at hb ⊢
 by_cases hg0 : 0 < g
 ·simp only[if_pos hg0] at hb ⊢
  have d1:=mul_nonneg (sub_nonneg.mpr hi) bi
  have d2:=mul_nonneg (sub_nonneg.mpr hv) bv
  have d3:=mul_nonneg (sub_nonneg.mpr hem) be
  have d4:=mul_nonneg (sub_nonneg.mpr hc) bc
  have d5:=mul_nonneg (sub_nonneg.mpr hx) bx
  rw[hk,hr,hg,hd] at hb; linarith only[hb,d1,d2,d3,d4,d5]
 ·simp only[if_neg hg0] at hb ⊢
  have d1:=mul_nonneg (sub_nonneg.mpr hi) bi
  have d2:=mul_nonneg (sub_nonneg.mpr hv) bv
  have d3:=mul_nonneg (sub_nonneg.mpr he) be
  have d4:=mul_nonneg (sub_nonneg.mpr hc) bc
  have d5:=mul_nonneg (sub_nonneg.mpr hx) bx
  rw[hk,hr,hg,hd] at hb; linarith only[hb,d1,d2,d3,d4,d5]

private lemma _d72 {x : ℕ → ℚ} {h H y m : ℤ} {db dp : ℕ} {fund : ℚ}
 (ac : EdgeLedger70 x h H y m db dp fund) (q : EdgeRate70) (p h0 : ℤ) (hh : h = h0)
 (hq : q.Good72 p h) (hi : 0 ≤ q.i) {mb : ℚ} (hm : (q.m : ℚ) * (m : ℚ) ≤ mb) :
 ((2 * q.k + q.r : ℤ) : ℚ) * db + ((q.k + q.r : ℤ) : ℚ) * dp ≤
  (q.k : ℚ) * (x 10 / 2) + (q.r : ℚ) * uDegree x + (q.e : ℚ) * yDegree x + (q.g : ℚ) * qDegree x +
  (q.i : ℚ) * (x 4 + x 5) + (q.v : ℚ) * x 6 - (q.d * h0 : ℚ) + mb +
  (q.c : ℚ) * ((x 18 - x 19) / 2 + yDegree x / 4) + (q.x : ℚ) * ((6 * (x 18 - x 19) + yDegree x) / 8) + (p : ℚ) * fund := by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,A,dn,bc,rf,pay⟩:=ac.due72 q p hq
 have hcap:=(Int.cast_le (R:=ℚ)).mpr pay;unfold EdgeRate70.due at hcap
 have hds:=(Int.cast_le (R:=ℚ)).mpr (show d≤ -h0 by omega)
 push_cast at hcap hds ⊢
 have h1:=mul_le_mul_of_nonneg_left A.ii (by exact_mod_cast hi : (0:ℚ)≤q.i)
 have h2:=mul_le_mul_of_nonneg_left hds (by exact_mod_cast hq.2.2.1 : (0:ℚ)≤q.d)
 have h3:=mul_le_mul_of_nonneg_left A.ic (by exact_mod_cast hq.2.2.2.2.1 : (0:ℚ)≤q.c)
 have h4:=mul_le_mul_of_nonneg_left bc (by exact_mod_cast hq.2.2.2.1 : (0:ℚ)≤q.x)
 have h5:=mul_le_mul_of_nonneg_left rf (by exact_mod_cast hq.2.1 : (0:ℚ)≤p)
 linear_combination hcap+(q.k:ℚ)/2*A.ik+(q.r:ℚ)*A.ir+(q.e:ℚ)*A.ie+(q.g:ℚ)*A.ig+(q.v:ℚ)*A.iv+h1+h2+hm+1/4*h3+1/8*h4+h5


def u6w : EdgeRate70 := ⟨1,4,0,-3,4,-7,2,0,2,1⟩
def u6x : EdgeRate70 := ⟨1,4,-1,-3,4,-8,2,0,2,1⟩
def u6y : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
def u6z : EdgeRate70 := ⟨1,4,-1,-3,4,-7,2,0,2,1⟩
def u60 : EdgeRate70 := ⟨1,4,-4,-3,4,-8,2,3,2,1⟩
def u61 : EdgeRate70 := ⟨0,30,-18,-18,12,-38,12,0,9,3⟩
def u62 : EdgeRate70 := ⟨1,4,0,-3,1,-9,2,2,2,1⟩
def u63 : EdgeRate70 := ⟨0,39,-38,-24,0,-44,16,75,12,2⟩
def u66 : EdgeRate70 := ⟨0,39,-36,-24,0,-47,16,73,12,4⟩
def u67 : EdgeRate70 := ⟨0,50,-50,-30,17,-61,20,40,15,4⟩
def u68 : EdgeRate70 := ⟨0,107,-107,-63,66,-129,42,0,32,8⟩
def u69 : EdgeRate70 := ⟨1,54,-51,-33,44,-67,22,47,17,4⟩
def u6q : EdgeRate70 := ⟨1,49,-43,-30,40,-61,20,26,15,3⟩
def u6t : EdgeRate70 := ⟨0,45,-36,-27,18,-55,18,9,14,3⟩
def u6u : EdgeRate70 := ⟨0,50,-30,-30,20,-56,20,0,15,4⟩
def u6v : EdgeRate70 := ⟨0,35,-33,-21,0,-43,14,26,11,2⟩
def u6r : EdgeRate70 := ⟨716,4708,-4708,-3222,716,-4708,2148,4708,1611,358⟩
def u6s : EdgeRate70 := ⟨8188,54188,-62376,-36846,81699,-124752,24564,0,18423,4094⟩
theorem uB9A {h:ℤ} (hh:h=8):u60.Good72 0 h:=
 _g72 0 8 hh (by decide) {z with i0:=4,v1:=8,k0:=1,r0:=4,e1:=4,g1:=3,u0:=2,x0:=1,d0:=2} {z with i0:=4,v1:=8,k0:=1,r0:=4,e1:=1,g1:=3,u0:=2,x0:=1,d0:=2} rfl rfl
  0x96346d16048c4e313144875100280506c134498f2380d23385168c01e0280400801c80440077c4b1a350ca2c091898a243a886a1188283625a0c6287d1c06144e75280941984141b0480900480440035d136400e2340a41082e07809011024082011001df33a916358b02787e1862422880120282609a24c791c06919c28b4600f0140200400e4022003be3d88a5b060a57848b505130c486d0944142ba539123d8e03062722940460c820a09824048024022001ae89b200711a0520841703c04808812041008800ef99c2 0x644904388b028060138216824 0x14a827493228861c860124121344390586e9504e9262c082f430092698a242e85020b0d803eb8a68898a62598135f05e12c41b4a41e0162b4541328c50c0245272e9a8240680a0d82851921b460145d38947410942350506c151ac10ea340b149c4a4a0c4a22884d20b0d822048104022003beea5413a48a3143009c1cba640900a0d9897250132400ec184a400d81002820dc4b520d08b332c38e12ac5a6e0d9212682c860046e0800e0090088006bd2c0a52687a1a0531081a04510d0161b0400801c80440077dd2 0x1280912207918058120290200500ab2909e20c791c06017830c48390584c1102001201100bd70509102c02004806405d1c1665594a459023c0d189c0428886214030268b12b098224801e86a1903894c40c0180099ba2b49422860170420d8290629052015ae0b32b0a622c811e06819838c4a390584c1624c120340c0248340981202900bd71ae053714ca111abe8e82c87c188232a82c564902248016c3f06c10028048040eecb92d8a1220831cc6815c3f0780580286e8b52686818c310881401080b23800138000b80b1be282990c62397d16294a1142f064108c41633c5053218c79018b28b14a5081c97811c82c666 rfl rfl rfl rfl
theorem uB86 {h:ℤ} (hh:h=8):u6w.Good72 0 h:=_dom72 (uB9A hh) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem uB87 {h:ℤ} (hh:h=8):u6x.Good72 0 h:=_dom72 (uB9A hh) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem uB88 {h:ℤ} (hh:h=8):u6y.Good72 0 h:=_dom72 (uB9A hh) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem uB89 {h:ℤ} (hh:h=8):u6z.Good72 0 h:=_dom72 (uB9A hh) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem uB9B {h:ℤ} (hh:h=8):u61.Good72 1 h:=
 _g72 1 8 hh (by decide) {z with i0:=12,v1:=38,r0:=30,e1:=18,g1:=18,u0:=9,x0:=3,d0:=12,f0:=1} {z with i0:=12,v1:=38,r0:=30,e1:=18,g1:=18,u0:=9,x0:=3,d0:=12,f0:=1} rfl rfl
  0x49a0223170958493a64ac919e42804849a02431721a256124e99293463112643c05849a824317a1c256925099332487909e414126a090c5e87095ac59654494164c790a2416089340450d12b09274c959233c8462091c49a0224978c5c2560c50311a64480a44140200400e4022003be31a1266088c5a860956693924c7d2603c05849a02231721a256124e311a6447909e4141268088c5c868958794924e49294447909e4160893404492f4344ac18a06234c88621488280400801c80440077dc6 0x3ccc4b24cc4ab003862b429c2418824 0x63612cd3b103d0b2495323288492091e3648d56b3f6c60f1eadb2924a2d25ec8e0216c8305699a022868958e138c4631112427904809126087095a3148c483119244990a4414022048104022003bee18e44b60489304393264c91024882418e44b6048a314393284c99024c85420a000f5c6394cd41243892970a1021282000800244b704d0f24a53276494622404f209063b12e01424c9104093214882004c0b02880440077dc650863812d41124bd0d4c953234092209063812d41128c10d4c9d32540932150828003d718e13340450d24a1c274084a08002000912d8124389284c999241889013c82418e84b704c93143d024c852208012028092011001df71952 0xc9b0e686d98228824582558e52d92eb463061184181b12dc93612d4925ac0c2fa384ac42dba68c9283b48342608810009008805eb82c4981601002403202e8e25c126f4b126a98986147895b19389497915442250684c63812dc7b504c93118c10f18b462c309d1264884c20d004cdd17a52114300b82106c14831482900ad712e09371ed89366c4c30a3c4ad12b0ca72c94923cc834260c12a0901a0601241a04c09014805eb927225c028318a2049751a4950c4b418e446d0600a0c6288095e4950c4c9911e4249048040ee8c52a86818c310881401080b23800138000b80b1b82ee5b3e68d99c263479256f94ea4a290c84163305dcb67cd1b33a3e42c24adf29d4945218482c666 rfl rfl rfl rfl
theorem uB9C {h:ℤ} (hh:h=16):u62.Good72 0 h:=
 _g72 0 16 hh (by decide) {z with i0:=1,v1:=9,k0:=1,r0:=4,g1:=3,u0:=2,x0:=1,d0:=2} {z with i0:=1,v1:=9,k0:=1,r0:=4,e0:=2,g1:=3,u0:=2,x0:=1,d0:=2} rfl rfl
  0x12c68da2c09189cba42e8801402436092224681845b0e25209440048258d1a865160497485d10d42310486c4b343a8d02cba62e9003a0862090da240691804b10408940e19d48b1ac5813c38e4835100240484c124448d0308b61c4a412880091112340c22c09422048058092932398d02c7261a900360b80909a240691804b10408940e19c2 0x6449023d0e22c0a01b02c024 0x14a02548d20457a16041146c0e0141b14d11314c463026be0bc25882148a3c02c568a82748a18048a4e4520e4480d0141b052924368c0288a5228e8212846a0a0d81a46012c410c4120225040ea5413a4a9143009c1c8a4168900a0d9a9504e9143009c1c8a4168901a02836008004d2a09d2548a1804e0e4520b4480506cd2 0x4a0244881e4601604908018014131cbf2dc932247895c5d48e4c7d195416230619724d84b36489103e0b21c85248500c09829b382605002402202dae8b526868188390980c010816a3830cbe26c91220781c2d50123518e41613064950408c01c0560480849524c1224405129003a0981402804077016d705c940380500c80640b11c1765b12644900380d16a4722004720b099324c22c498244801043894840a0160324b02047f120350700420526e8c52b0a21e0731043204290c0148002b80b6b8000b80013828488164550a39200300420506e3598a65c89560296c18355512428d498058ac6b314cb912ac20c1aaa892146a4c04520b158d66299722296c18355512428d4980954162b56282990c62c80e5f458a52847082918c41633c5053218c59018b28b14a508e105231c82c666 rfl rfl rfl rfl
theorem uB9D {h:ℤ} (hh:h=16):u63.Good72 4 h:=
 _g72 4 16 hh (by decide) {z with v1:=44,r0:=39,e1:=38,g1:=24,u0:=12,x0:=2,d0:=16,f0:=4} {z with v1:=44,r0:=39,e0:=37,g1:=24,u0:=12,x0:=2,d0:=16,f0:=4} rfl rfl
  0x183430cd9120b462b2e9d326159104043408480b183430cd9120b48c18acba74c9856441010d020b001000960d0c336448c18acba74c9856441010d0212082c71866c8105a460c569932c48b1127429d050619b20416918315812954264ca122742a1058230d5924ec08e18b4075899624208e720a011020012011000d730d1914cbc8d18b0082089621988240400801c80440077cd6 0x4ecc6324ac4db063882b22b02c024 0x83618ce1264c58f22d0244e8cba0928365cd5e3313d44a2f14ae2a92ea05cc412b0caa28a8305631b8c6909b2046204a9d23026d0498c2568c891a81460ac140231048b1ab258811c316a05241198423904808812041008800ef8c6cb1ab258811c8149044c08e412022048104022003be65106e31a426c8118812a748c09741263095a32246a05182b042508c412004001231b2c6ac96204720524113023904808812041008800ef9952 0x65c0a3ae618e05a31648564422c088963218f482302058ce6376513b220c49018bcc25408a7209013028012011016d7462954340c41c83c0600840b51d944ec883124062f98a4c25588a72091944acc83124062f309562298865209005b5c182540d00c02201902c470002758d5924ec082f23862d409cc239c82498dc40546492b120bc8e18b662c98ac72463d1144c4194834016d7028371adc6b52499023062b1aa92a51a90aa32082c0040024c35b0d68319b1e416116354a5483519544390582 rfl rfl rfl rfl
theorem uB9E {h:ℤ} (hh:h=16):u66.Good72 1 h:=
 _g72 1 16 hh (by decide) {z with v1:=47,r0:=39,e1:=36,g1:=24,u0:=12,x0:=4,d0:=16,f0:=1} {z with v1:=47,r0:=39,e0:=37,g1:=24,u0:=12,x0:=4,d0:=16,f0:=1} rfl rfl
  0x31a186608905a315a34e9132f48c1702c05831a186608905ac60c568d3a44cbd2305c0580080048c68619822c60c568d3a44cbd2305c09041638c3304082d63062b48997a45e893a14e828f0ce10a0b4a2c78af89167205a461971061c119702c56230d4124ec18e18b5075e997a4208e720a011020012011000d730d01148bd8d18b10820897a1908240400801c80440077cd6 0x4ecc6324ac4db003882b62852214824 0x83618cf9264c40f62cea44e8cba0928365cd5e3313d460f28ae2a92ea05cc412b0e828a8305631b8c69c9820c61d4a9d23026d04829c256808b1a7540a4ac110231048bda82429831c3169d5241198425104808812041008800ef8c6cbda82429831c7549044c094412022048104022003be65106e31a72608318752a748c0974120a7095a022c69d50292b05408c412004001231b2f6a090a60c71d524113025104808812041008800ef9952 0x3b6e5daa22c168c589159755bd2898883de19a42610606e6370513b220c59018bcc253a8a7209013028012011016d7462954340c41c83c0600840b51c144ec883164062f98a4c255e8a72090144acc83164062f30957a298865209005b5c182540d00c02201902c47000275ed4124ec082f63862d3a9cc239c82498dc40540492b120bd8e18b662c98ac72463cb144c4194834016d7028371adc6b52481063062b1aa92a51a909232082c0040024c35b0d6831981e416316354a5483519244390582 rfl rfl rfl rfl
theorem uB9F {h:ℤ} (hh:h=16):u67.Good72 1 h:=
 _g72 1 16 hh (by decide) {z with i0:=17,v1:=61,r0:=50,e1:=50,g1:=30,u0:=15,x0:=4,d0:=20,f0:=1} {z with i0:=17,v1:=61,r0:=50,e1:=10,g1:=30,u0:=15,x0:=4,d0:=20,f0:=1} rfl rfl
  0x79a8265178f5ac943d4cbd2706c10c42e905831b1e6a09ae605178f5ac41a4dc1b048d0dc418022048104022003be63cd41328bd8e1eb59287a997a4e086217482c18d8f3504d73028bd8e1eb588349b824686e20c011024082011001df3002001231a9e68092e5ec68f58c3bd4a8d1f04510dc4180200400e4022003bee3ccc1028b58c1ead9267a927226485920a04b5384322d28b25ab38a461481f51860c41f5048b40b1588f350499306387ad7a9a724288f2209011020012011000d73cd01164bd8d1eb08a32889ea1c88240400801c80440077cd6 0x64cc7b27ac51b0038a2b62a3a422824 0x146c3d9c16207b16292bd467109e412146c31a8f66a5881ec59253440a4a9519042490603db8f68719820c6264c8524028d048f5a824c70f5b1d411485119e42c9048098a62c78f5ca15114a5121e44f5094414024050124022003bee28e5d350498e3ca622841a011e82400400247b704d8f14a5ea79c94a23805920908bb1ee01414c9902ead04809ea12882804c0b02880440077dc6128a371ed0e330418c4c990a4804f2090a3874d011634f28889d058087a0900200091ed8126385287a9a724288a016482422e87b704c53163cbaa40e027a84a20a012028092011001df71952 0x466c89a2d665d8a20f160c568949e4bc118d184610606c7b63cd5bb42465af50bb8d1eae0a5e9612314884b40d0982003802402202dae8b526858148290500e010ad7369c5282ee978626182d5c896c44a39a197685fd0b941a331ee4f38252ab250c7901eb9126f48c554282847a0c09829b399743dca36e0a9464c8995e6533d4829119424506079d0f72b5b82a5193227978a5c51315482910d4180000bb2723dc556c0a1462c8325cc968859044238a43910600506e000ae8bd2908a1805c108360a418a41480aeb80013816a382f85b6669699ee63479857994ba4a591784163305f0b6ccd2d33a3fc2c30af3297494b22dc82c666 rfl rfl rfl rfl
theorem uB9G {h:ℤ} (hh:h=16):u68.Good72 2 h:=
 _g72 2 16 hh (by decide) {z with i0:=66,v1:=129,r0:=107,e1:=107,g1:=63,u0:=32,x0:=8,d0:=42,f0:=2} {z with i0:=66,v1:=129,r0:=107,e1:=107,g1:=63,u0:=32,x0:=8,d0:=42,f0:=2} rfl rfl
  0xfda926a97a05bad40818c21621047c11843ed05861b3f6a49e360a97a05bc4144c411f05b508c6818022048104022003be67ed49354bf8e40b75a81031842c42088c21f682c30d9fb524f1b054bf8e40b7882898822da846340c011024082011001df3002001261abf6849635fc6a059c38818bb519044a908c68180200400e4022003bee7ecc9054b78c40af5a61031061c2d6875a0a09dd314c0694d50b0504bb0a4b3c842f1892c442f0537c0b1589fb524b5b0e3902d1031861c4548c6b409011020012011000d77ed091d6bf8d40b2123548840c11ad0240400801c80440077cd6 0xd6cd0321034663023952be28764484824 0xa9b2066236891fc5eb4a2061d84305048a9b1a6a819d96247f169d48d51ad2cd46f90a7418125ad871c8168818c30e22a46fd10d6812022040024022001ae496b61c7205b0922a46fd10818235a04808812041008800efb95381035091e360a81d91cc2316850209001000954e903724e0b1e3d5291031c4cc516884140a012024012011000d754e903724e0b1e3d52930945a2103044140a012028092011001df7184a9b881a6487190538ec8c6110b4281048008004aa7281b12505871ca940818c26620b4420a050088100090088006baa7281b12505871ca9418482d10818220a05008812041008800efb8d2 0x18b632d103326c49054b38b32a75a55a8f82220830bad8605518c4f3cf1f93982dbaacfaa1371d45457730df2279d034660800e00900880b6ba2d49a160520a414038043adbc06c262a325517905dad60d69021226b4640a0eb41813bae4605818d0f3d21f945830bab8fad13729f255150c97c179d034668cd2d09a1c06c148460e428a41480aeb8304a81a0630c0190280420002e0526e0004e05a8ea5bc89ad55aa480a76b28c85e4825d569201d7595f941bd102e46a5bc89ad55aa480a7217de8984825d569201d7595f941b5902e466 rfl rfl rfl rfl
theorem uB9H {h:ℤ} (hh:h=32):u69.Good72 1 h:=
 _g72 1 32 hh (by decide) {z with i0:=44,v1:=67,k0:=1,r0:=54,e1:=51,g1:=33,u0:=17,x0:=4,d0:=22,f0:=1} {z with i0:=44,v1:=67,k0:=1,r0:=54,e1:=4,g1:=33,u0:=17,x0:=4,d0:=22,f0:=1} rfl rfl
  0x10b504cb2f22b59a8869a8241a8dfa2128580b10b504cb2f6388ad66a21a6a0906a37e884a0b001000942d4136388ad66a21a6a0906a37e884a12c82c7636a89425e317335a058999031631468828a08a38161b14b5612dcbca2eaab5c2b147287fc8de98874128d02c56242d4126cc18e22b40a41e1a6dc90b21d882c0440800880440035ec35aa16809165c4563250cd3c344250b0140d6a85a02459731a4563250cd3c344250500080048d6a85a024c69158c94334f0d1094259050ec6d11184b862d66b00a1331c40c318b08514114702c3685a02259731a4563752cd38b4ae113642d9058242d01166bd8d22b0094215a38688b21cc82c0400801c80440077ec6 0x1b3322ca1b14cc00e2cad8a01a3a456828 0x426c0a33663528a1e3158103128c58628e0e14161bdcd9fb5aacc705183ca2bc2a5128289463c319f070a0c15b06e0a8c5a6880c5804f34e34635144490b34161b05862d444462d66b00a1a31c40c3848b1a114702c3609320c7115a053252ad216468514343c05808812041008800efba1370559b418b4d1018b009c29c68c67e88920b0d9a13705462d344062c0270a71a319fa224859a0b0d802001309b82acda0c5a6880c5804e14e34633f44490586cd2 0x131b2568cd99a62884258315a552312a54623211b4181b1475aab584772e28b451cb70a8a27de9451c3d6887b40c15824597b1c456b110d36f48d9121420051bdbe2426a79c5ddd6ef59bd59c5065310b842508d78183b054370807745a9342c0a4148280700879722d8122cbd8ee310b6211a480dba1528301035d9b61a5511284bc62e1033162b18a2aa33285a20c0d82ca38001382d23936e926b2baa89929ae8a291789096aea49251a92b5282c620648c9b7493595d544c94d22f63130484b57524928d495a9415d1032466 rfl rfl rfl rfl
theorem uB80 {h:ℤ} (hh:h=64):u6q.Good72 1 h:=
 _g72 1 64 hh (by decide) {z with i0:=40,v1:=61,k0:=1,r0:=49,e1:=43,g1:=30,u0:=15,x0:=3,d0:=20,f0:=1} {z with i0:=40,v1:=61,k0:=1,r0:=49,e1:=17,g1:=30,u0:=15,x0:=3,d0:=20,f0:=1} rfl rfl
  0x3cd41328bc7ad56a1ea68c906a374884a1402c3cd41328bd0e1eb55a87a9a3241a8dd221282c0040024f3504d0e1eb55a87a9a3241a8dd221284a20b1d69aa24f17895cb5681620640b38c4a22093822520586c4b5584b22f1eba5ad66ac4a4a1af232a61eb049440b1588f350498b04387ad02a877a9b2242887120b011020022011000d7b0d6c79a826ad8145e3d6912c339462512035906008812041008800ef8d6a79a02451721a3d62d50ad3b0ae5109416002001235a9e680921a3d62d50ad3b0ae51094251058eb4d11178b84ad5ab00a1031faa31670849c112902c3679a02251721a3d63252ad38a4acd13142c505823cd01156bd0d1eb009a213a37a88a21ac82c0400801c80440077ec6 0x18b31ec9eb144c00e28ad0a01a7244e828 0x1e360516b317f450f12ac08669459c312906c20b0de46ce5acb663268c1e3d5d8527d4554a2d618bc8361060ac16167511112b56ac0287347ea8de22b4844a40b0d82445821c3d6814814a7485119e44f50a2416022048104022003bee78e016167511112b40ab0a07347728c7a15a82c36008004bc740c2d6e95b227618895e0608e8e31e28f442c20606c12024012011000d778e8185add1366c44af0312aa72947a216707320c0d824050124022003bee309e3705459d34404ac026c271cd19ca21e856a0b0d8020012f1c82eb5b256a89586025701623a30c7883d10b08181b0440800480440035de3905d6b64499b012b80b4aa5ca41e8859c1cc8303608812041008800efb8d2 0x8ed90345acc9b1441e2c12ad029669562312308da0c0dad7169bf76d498dda3e18125eb5691582ce39c486ea117081a333ce5e3865283118c0f2eaab622a14d146ec2be87020c11ad7369c528376978624982d5c456f7522f631c4a6ea192a81a33000270001764e07b704ca3043d92d22a5ea7ca94036686aa0c10b604d93128c10f1eb8e27889403c888013c8301007714c6745e948450c02e0841883148700a4940388b427082198440211ee8f39255432a447af44ac85f48e822aa848a0c098a6b3a334b21c06a118390b00421648e8c52b0921a06412c310829120148000b8001382ceb894ab2da0dda508645a3d609494cd4d54d9520948585060ac4a5596d06ed28407ac129299a9aa9b2a41290b0a1c883056252acb6908645a3d609494cd4d54d952094858508dd8182b5116e84eb27aa88729a94a2917ec569ea4925090a2b0282b420648c8b7427593d544394d22f5a13362b4f524928485158141529032466 rfl rfl rfl rfl
theorem uB83 {h:ℤ} (hh:h=128):u6t.Good72 1 h:=
 _g72 1 128 hh (by decide) {z with i0:=18,v1:=55,r0:=45,e1:=36,g1:=27,u0:=14,x0:=3,d0:=18,f0:=1} {z with i0:=18,v1:=55,r0:=45,e1:=27,g1:=27,u0:=14,x0:=3,d0:=18,f0:=1} rfl rfl
  0xc686d98224968e56a53a44cdd21e45c0a0160c686d9822496a18395a94e91337487917016002001231a1b6608a18395a94e913374879170249058e36cc1024b50c1cad2266e924a25a856a0a043d3842d2d1eb232b38a454c81691851c41c3047ec0b1588db50496b043872d129dba69290923b48280440800480440035cdb404522f43472c12a09232489ba1908280400801c80440077cd6 0x5acc7326ec503003892b42a92424824 0x49b0e66ed881e859b4add19c426d04969b366b1998bba3078f574549b5021e28a787590d14182b1addbb30410c409e92680a011c8246ed01143472ca49c9232488da15a824048db043872d24a4924248cda26e85b20a011024082011001df7126e39a3766082186d3d24d0040624ddbb30410c369e9268047208001000924dc7346ecc10430da7a49a0080d2 0x105b1d68a9993628836582559d53452e84631e1184181b4edea3656d69219b4362f24b93ac1aac75c626110d233350346608810009008859eb82c498160100240322ce8e35c1c6e29b127018a461478d5b9138d48222108082350684c9381cdcbb504cdb124c10f24b492c489daa66c85220d052cdd17a52114300b82106c1483148290b2d71ae0e372ed8939ac5230a3c6ad1ab11a74094d23135034260c12a0901a0601241a04c09014859eb9b7239c028498a206d7095a6d5124a2519344a50600a1262880e5e6d5124cdd12d426d048400ee8c52a86818c31088140108b323800138000b8a71bc2e296b0bea82a298cca2317a4562fa493a8a6908d88166385c52d617d50545318bc6c4c48ac5f4927514d2119902cc66 rfl rfl rfl rfl
theorem uB84 {h:ℤ} (hh:h=128):u6u.Good72 1 h:=
 _g72 1 128 hh (by decide) {z with i0:=20,v1:=56,r0:=50,e1:=30,g1:=30,u0:=15,x0:=4,d0:=20,f0:=1} {z with i0:=20,v1:=56,r0:=50,e1:=30,g1:=30,u0:=15,x0:=4,d0:=20,f0:=1} rfl rfl
  0xc687998225168f56b939e4ce122145c0b0160c68799822516b183d5ae4e79338488517016002001231a1e6608b183d5ae4e793384885170251058e3ccc1028b58c1eacf2670926226485920a04b5384322d28b25ab34a4634812d1858441f5048a40b1588f340458d1eb0f277096623288992090f34044f2f6347ac28a0a232889c21788280400801c80440077cd6 0x64cc7b270c51b0038a2b62ab2428824 0x51b0f6705881ec59e4ae119a427904851b0c6a3d9a96207b16494d10792a04639092418386808b1a3d6564e5119444790b241202479831c3d6945251214467913842f105008812041008800efb8a3870d011634f28ac9e011e8200040024a3a1edc133cc58f709dc25809e209012024012011000d728e87b704cf3163e027085e208012028092011001df718451bb86608318793d64d008f410002001251c8f6c091e60c7384ce12404f1048088100090088006b94723db02479831d013842f104008812041008800efb8d2 0x119b2268b599762883c58315a253692e74635e1184181b1edcf361ed49296c142fe387ac82e6a6cc9052312d0342608810009008859eb82c498160100240322ce8e3dc1e6e29b127198a861c78f5b9938f4823a108c823d0684ca381edccb504cf3128c18f28b4a2c509e0267885420d052cdd17a52114300b82106c1483148290b2d71ee0f3732d893aac5430e3c7ad1eb0da72c94f23155034260c12a0901a0601241a04c09014859eb9e723dc028518b207970a5a795144a2919044b50600a1462c80f5e795144ce11324279048400ee8c52a86818c31088140108b323800138000b8a71bf2ff9b0a6a821e98a5a2257a45629a48fe8a3908b48164be5ff3614d5043d312bc5a4c48ac53491fd1472114b02c966 rfl rfl rfl rfl
theorem uB85 {h:ℤ} (hh:h=256):u6v.Good72 1 h:=
 _g72 1 256 hh (by decide) {z with v1:=43,r0:=35,e1:=33,g1:=21,u0:=11,x0:=2,d0:=14,f0:=1} {z with v1:=43,r0:=35,e1:=7,g1:=21,u0:=11,x0:=2,d0:=14,f0:=1} rfl rfl
  0xc685598223968b567d3a14cad2702405031a1566088e5a460b567d3a14cad27014002001231a1566089182d59f4e8532b49c08e41438ab304072d2305ab42995a456891a146828d2ce108cb452c6eaf8913f2052c616f1057c116f02c5622ad41246c08e16b48756995a41c8e320a011020012011000d72ad01142bc8d16b0881c895a1848240400801c80440077cd6 0x46cc5b232c00e1cac8ac115a256824 0x39b0b66b9881e45e0aad1f025504919b2a6add9892a3078a56fd495508d288586413f4182b14dc10230ca7c195a4428981168240448d16b30756955a31c88aa14682404b102385ad38a47232a895a11c8240440902080440077dc39b8b6808118553e0cad21d44c04861cdc10230aa7c195a43a898116824004002473716d010230aa7c195a43a898090d2 0x376c4da2167c8a20a965164d4954a25218ef84610606c7b842dddb644e83154c28f1eb60c649d1a514905040d0d8240480240222cdae8bd28860168310780c010966a3c302db82639811f068f5984ad4ef931e48a10608dd0b720a8e6448a35f85ab488d13c41402a8d98e64488b61192ab48711954122003ba3722dc3c6c0a0e6248235c8d6e15a540ca8f190605306ea68cf0c8b700a0e624841d02ab4781402650580c92c0700a00900c96623a3702dbbc6a098e6047a35a8d6694e32a3603190605306e000ae0004e8ad2507a1404c0c82606408a4148b2eba36c8da2166a18a1f45a352552a346b912a4161b46d91b442cd0f54b28b46a4aa5468d7225082c366 rfl rfl rfl rfl
theorem uB81 {h:ℤ} (hh:h=64):u6r.Good72 0 h:=
 _g72 0 64 hh (by decide) {z with i0:=716,v1:=4708,k0:=716,r0:=4708,e1:=4708,g1:=3222,u0:=1611,x0:=358,d0:=2148} {z with i0:=716,v1:=4708,k0:=716,r0:=4708,g1:=3222,u0:=1611,x0:=358,d0:=2148} rfl rfl
  0x192dd002193864b9c024c9a404993380a98655990cb34259904054c3050b32a8064b7401264e2010c9c325ce5990cb34201264c2049918240480a02480440077cc0192dd00219381669f92e7009326901264ce02a6195664259904054c3050b32a8064b7401264e2010c9c0b34fc9739664201264c2049918240480a02480440077cc008004acca60192dc8b34dc9730049934009326701264ca024c98d664100864c14380970b880c966d8653004b875acc9206e59980aff32015fe62039f8c206e598283604b85ce194e012e1dab32581b966802bfccc057f99166430192cc406e59828360192dcc0499381669d92e6acc94010c98804993081264608011024082011001df3580325ba0043270c9738049934809326701530cab32196684b32080a9860a1665500c96e8024c9c402193864b9cb32196684024c9840932304809014049008800ef980325ba00432702cd3f25ce01264d2024c99c054c32acc84b32080a9860a1665500c96e8024c9c40219381669f92e72cc84024c9840932304809014049008800ef980100095994c0325b91669b92e6009326801264ce024c994049931acc82010c982870064b7100864da59a664b9602a61a0049933009326401264c2024c982400c96e659a764b9a59a5809326800ccccc016cd90b34300864c4024c982800c96e6024c9c0b34ec9735664a00864c4024c9840932304008812041008800ef9ac2 0x93271c9740030677004326b2cd29664601264c4024c9820 0x64b3a2cca4025c3c411f8f7c3296b32401cfc6300dfcc40419982436053e9d0044d3980fbbf104c15dfbfa5810666900f98d0095818c0b4b310106660a1580970f55994c04b87943298b32481cfc6400dfcc792e08138be090d80970f659952194d5992809c5f4015fe650191bc792e100970e090daccaa057f9cc0e7e384329c025c3b5664b00dfcce032598c0970b0839f860a0d822048104022003beb32a80970f402bfce6057f9c2194e5992c037f3480c9662c970415fe30506c11024082011001df328064b3aacca6025c3ca194c599240e7e32006fe63c9704083330486c064b3b2cca90ca6acc9404199a00aff328096863c970804b870486c0200095995404b87a015fe7302bfce10ca72cc9601bf9a4064b3164b820aff18283608812041008800ef9952 0x17fce801f31c804b87880627ef0192cd90ca5807cc6900f98c6070b988021930506c02e63ae4ba8021cbc80219379669c01731b2664b00b98cdb3218063260a004b87b012e17505479e2064b1c002193780970ed00be3d80a8f3a004b873efe88057d7842a3cb060cc930348a42307215814021c97600325bb80864725994725cfb3114090572012646300be3c36620504d18a561443c0e82d8821852240290001714d67059d7000274529142c0a4170420a00842c91c02e639e4ba4021cbc00219369669801731aa664900b98c8018c98f6640a002e639e4ba4021cbc0b34c00b98d53324805cc6400c64c7b3208043260a002e639e4ba4010c9b4b34c00b98d53324805cc6400c64c7b32080872e0a156aaa710a592e8fd59e59a5f109259a471086021d988021930516aaa710a592e8804326c2cd2f88492cd238843010ecc5f560506 rfl rfl rfl rfl
theorem uB82 {h:ℤ} (hh:h=64):u6s.Good72 0 h:=
 _g72 0 64 hh (by decide) {z with i0:=81699,v1:=124752,k0:=8188,r0:=54188,e1:=62376,g1:=36846,u0:=18423,x0:=4094,d0:=24564} {z with i0:=81699,v1:=124752,k0:=8188,r0:=54188,e1:=62376,g1:=36846,u0:=18423,x0:=4094,d0:=24564} rfl rfl
  0x8002401000908feeec1e751cc03ffb8823fbf01e750d264ce79c07ff3202ffa6301ffcc43cea18280500b00480440035c23fbbb069d67300ffee208fefc007ff3589f91e705ff4c63cea18869d63080ffe60a023fbbb079d47300ffee208fefc007ff3706f97e701ffcc80bfe98c59d8310f3a86103ff8c160001b826058144022003be6b047f7750f3a8e40bfe9c411fdf78f3a86832673cc03ff99003ffb180ffe621e750c14026050024022001ae11fddd43cea3902ffa71047f7de27e479807ff32007ff631e750c403ff98479d4305009816051008800ef879d47508feee80bfe9c011fdf7079d46904b7bca03ff98c03ffb10f3a8610d3acc1400ffe7608feeea1e751c817fd38823fbef11f27cc03ff99003ffb18f3a86201ffcc23cea182c04c0b02880440077c07ff3a847f77405ff4e008fefb83cea3488f93e501ffcc601ffd8879d430869d660a14608feeea1e751c817fd38807ff70047f7de3cea1a0c99cf300ffe6301ffcc43cea182804c0a00480440035c23fbba879d47205ff4e201ffdc011fdf789f91e601ffcc63cea18807ff308f3a860a01302c0a2011001df0f3a8ea11fddd017fd38007ff6f047f7dc1e751a412def280ffe621e750c21a75982801ffcec11fddd43cea3902ffa7100ffee008fefbc47c9f300ffe631e750c403ff98479d4305809816051008800ef80ffe7508feee80bfe9c003ffb7823fbee0f3a8d223e4f9407ff310f3a8610d3acc1428c00800480ffe7308feee401ffdb411fdf6069d6680f3a8ce3cea194c19df180ffe6105ff4c14386bf2b888fee6d02ffad81afcbac07ff3496d7c6653600c9126eb88a6c03093d8260a0dc8020009004002423fbbb069d67300ffee208fefc007ff358f3a86932673ce0bfe98c69d63080ffe60a023fbbb079d47300ffee208fefc01ccd7700d3e6905339cc03ff99017fd318f3a8610e66ac160011b926069148420a42602c042001ae11fddd834eb39807ff71047f7e003ff9ac4fc8f382ffa631e750c434eb18407ff305011fddd83cea39807ff71047f7e003ff9b837cbf380ffe6405ff4c62cec18879d43081ffc60b0000dc1302c0a2011001df00027b047f7750f3a8e40bfe9c411fdf78f3a86832673cc03ff99003ffb180ffe621e750c14026050024022001ae11fddd43cea3902ffa71047f7de27e479807ff32007ff631e750c403ff98479d4305009816051008800ef879d47508feee80bfe9c011fdf7079d46904b7bca03ff98c03ffb10f3a8610d3acc1400ffe7608feeea1e751c817fd38823fbef11f27cc03ff99003ffb18f3a86201ffcc23cea182c04c0b02880440077c07ff3a847f77405ff4e008fefb83cea3488f93e501ffcc601ffd8879d430869d660a14608feeea1e751c817fd38807ff70047f7de3cea1a0c99cf300ffe6301ffcc43cea182804c0a00480440035c23fbba879d47205ff4e201ffdc011fdf789f91e601ffcc63cea18807ff308f3a860a01302c0a2011001df0f3a8ea11fddd017fd38007ff6f047f7dc1e751a412def280ffe621e750c21a75982801ffcec11fddd43cea3902ffa7100ffee008fefbc47c9f300ffe631e750c403ff98479d4305809816051008800ef80ffe7508feee80bfe9c003ffb7823fbee0f3a8d223e4f9407ff310f3a8610d3acc1428c00800480ffe7308feee401ffdb411fdf6069d6680f3a8ce3cea194c19df180ffe6105ff4c143823fbb882ffa6d00ffed808fefac1c23f480945680f3a8cc04a2990510ef0869d660a242 0x1a759c411fdf8045daee05ff4d601ffda807ff33079d4641e750c460cef824 0x47f73a00ffe720d7e5e2a6c01c0cf8ff7817fd6b01ffcd1021f194309d708bd9260a0d82ffa74027e4e608fefc455e438057d2ef00ffed6097a9a408fc341259c650735fc2097a982c0d3ace201ffdbc11fdf700ffe691e750ce64ce79417fd32047f7631a758c203ff9828067dcec08fc1d04ee238807ff6f047f7dc0cfb9b3c7c505ff4c811fdd8c9dc43088bcc60b0008dc11020012011000d70b4c6ee03dcdc403ffb7823fbee06a61d81a985a417fd32047f76303dccc407b998447c9f05803ff9d83cea38807ff6f047f7dc27e479417fd32047f7631e750c43cea18407ff3050000ce08812041008800efb847f73b00ffe740d7e5e6a6c01c80bfeb680ffe6a810f8ce184eb8c11fdf08bd9260a0d80ffe7553600e605ff5b807ff3594d8069810f8d06baeb9011fdf108fee610d7e5c141b008002411fdfb8f3a8760d3ace601ffdc481d33589f91e705ff4c802ffb8c69d63080ffe60a019f73c023fbf7047e0ec27711cc03ffb8833ee6ef1f1c17fd3200bfee327710c222f3182c0023704c0a00480440035c2d31bc823fbf701ee6e601ffdc41a987706a616b05ff4c802ffb8c0f733101ee66111f27c1600ffe78047f7ee1e751cc03ffb889f91e705ff4c802ffb8c79d4310f3a86101ffcc1400033826058144022003bee328423fb9d407ff3986bf2f253600e205ff5b007ff34c087c660c275c408fef845ec930506c07ff3a29b007202ffada03ff9a8a6c0344087c6735d75c608fef8847f73086bf2e0a0d804001208fefd879d43a869d67200ffee040e99a84fc8f302ffa64017fdc634eb18407ff30500cfb9dc11fdfb023f07513b88e401ffdc019f736f8f8c0bfe99005ff7193b886111798c160011b824048024022001ae1698de011fdfb00f737200ffee00d4c3b43530b502ffa64017fdc607b99880f733088f93e0b007ff3b823fbf60f3a8e401ffdc04fc8f302ffa64017fdc63cea18879d43080ffe60a00019c12028092011001df71952 0x22749d02cec3906bf2f108f7bde23fb9b00bfeb5859d8692daf8ca2cec18d04497082ffa60b0d86bf2f61afcaea47f71c017fd3786bf2ed087efd8b6be1a6530933f9794e504ff6c879c5b82c6608fefd823fbba85ff47001ffcde08fefb4399ab60f3a869034f8ce319b9908ad3f0816bde0b0985aa3879d476047f7ea3cea1d017fd38007ff6f0f3a8da5b5f1a44fc8f280ffe63113a4c233eb382c0f3a8e20bfe9c003ffb7823fbee1e750ce64ce79407ff318f3a86201ffcc211fdd8281007714c67139a3e808fefcc8ad3f889632f005ff4dc01ffdb44e68f58399aea2200dce034f994319bb112c6560c01675ca6c0398b3e9f23ce2de03bf89b413fdb614d806a113a4d298491994d803241b61e21875cc162b29b00e62cfa7c8f38b78027fb6c29b00d422749a530923329b0064836c3c430eb98477f13058aca6c0398b3e9f253600e23bf89b413fdb614d806a113a4d33f09198c030f10c3ae613ce2dc162b50209d7405138e408fefc4169e77807ff6b05138d201ffda03cea3285138631705fc20bfe982c0413ae80a271c811fdf8851387005ff4d801ffdac144e34807ff6819618ca19bdf84169e70586 rfl rfl rfl rfl
theorem uCCV {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) := by
 have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,uhy⟩:=row
 have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee
 refine ⟨?_,?_,?_⟩
 ·(have h:=_d72 ac u6w 0 8 (by omega) (uB86 (by omega)) (by decide) le_rfl;unfold u6w at h;push_cast at h);linear_combination h
 ·(have h:=_d72 ac u6x 0 8 (by omega) (uB87 (by omega)) (by decide) le_rfl;unfold u6x at h;push_cast at h);linear_combination h
 ·(have h:=_d72 ac u6y 0 8 (by omega) (uB88 (by omega)) (by decide) le_rfl;unfold u6y at h;push_cast at h);linear_combination h

theorem uCCb {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 6*db+5*dp≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 30*db+30*dp≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;have fee:=(Int.cast_le (R:=ℚ)).mpr ac.mass;push_cast at fee;obtain ⟨hh,_⟩:=row)
 refine ⟨?_,?_,?_⟩
 ·(have h:=_d72 ac u6z 0 8 (by omega) (uB89 (by omega)) (by decide) le_rfl;unfold u6z at h;push_cast at h);linear_combination h
 ·(have h:=_d72 ac u60 0 8 (by omega) (uB9A (by omega)) (by decide) le_rfl;unfold u60 at h;push_cast at h);linear_combination h+(3)*fee+(3)*yd
 ·(have h:=_d72 ac u61 1 8 (by omega) (uB9B (by omega)) (by decide) le_rfl;unfold u61 at h;push_cast at h);linear_combination h

theorem uCCc {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)) :
 6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧
 39*db+39*dp≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 refine ⟨?_,?_⟩
 ·(have h:=_d72 ac u62 0 16 (by omega) (uB9C (by omega)) (by decide) le_rfl;unfold u62 at h;push_cast at h);linear_combination h+(1/10)*fee+(11/10)*yd
 ·(have h:=_d72 ac u63 4 16 (by omega) (uB9D (by omega)) (by decide) le_rfl;unfold u63 at h;push_cast at h);linear_combination h+(15/4)*fee+(165/4)*yd

theorem uCCd {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)) :
 39*db+39*dp≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 (have h:=_d72 ac u66 1 16 (by omega) (uB9E (by omega)) (by decide) le_rfl;unfold u66 at h;push_cast at h);linear_combination h+(73/25)*fee+(949/25)*yd

theorem uCCe {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)) :
 50*db+50*dp≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 (have h:=_d72 ac u67 1 16 (by omega) (uB9F (by omega)) (by decide) le_rfl;unfold u67 at h;push_cast at h);linear_combination h+(8/51)*fee+(1024/51)*yd

theorem uCCf {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)) :
 107*db+107*dp≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;have fee:=(Int.cast_le (R:=ℚ)).mpr ac.mass;push_cast at fee;obtain ⟨hh,_⟩:=row)
 (have h:=_d72 ac u68 2 16 (by omega) (uB9G (by omega)) (by decide) le_rfl;unfold u68 at h;push_cast at h);linear_combination h

theorem uCCg {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)) :
 56*db+55*dp≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 (have h:=_d72 ac u69 1 32 (by omega) (uB9H (by omega)) (by decide) le_rfl;unfold u69 at h;push_cast at h);linear_combination h+(47/5)*fee+(94/5)*yd

theorem uCCW {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)) :
 51*db+50*dp≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund ∧
 6140*db+5424*dp≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8) := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 refine ⟨?_,?_⟩
 ·(have h:=_d72 ac u6q 1 64 (by omega) (uB80 (by omega)) (by decide) le_rfl;unfold u6q at h;push_cast at h);linear_combination h+(26/3)*fee+(26/3)*yd
 ·(have h:=_d72 ac u6r 0 64 (by omega) (uB81 (by omega)) (by decide) le_rfl;unfold u6r at h;push_cast at h);linear_combination h+(4708/3)*fee+(4708/3)*yd

theorem uCCY {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)) :
 45*db+45*dp≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 (have h:=_d72 ac u6t 1 128 (by omega) (uB83 (by omega)) (by decide) le_rfl;unfold u6t at h;push_cast at h);linear_combination h+(9/8)*fee+(9/8)*yd

theorem uCCZ {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)) :
 50*db+50*dp≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;have fee:=(Int.cast_le (R:=ℚ)).mpr ac.mass;push_cast at fee;obtain ⟨hh,_⟩:=row)
 (have h:=_d72 ac u6u 1 128 (by omega) (uB84 (by omega)) (by decide) le_rfl;unfold u6u at h;push_cast at h);linear_combination h

theorem uCCa {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)) :
 35*db+35*dp≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund := by
 (have hh₀:=ac.hh;have yd:=ac.yd;obtain ⟨hh,_,_,uhy⟩:=row;have fee:=(Int.cast_le (R:=ℚ)).mpr uhy;push_cast at fee)
 (have h:=_d72 ac u6v 1 256 (by omega) (uB85 (by omega)) (by decide) le_rfl;unfold u6v at h;push_cast at h);linear_combination h+(26)*fee

theorem uCCX {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)) :
 70564*db+62376*dp≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8) := by
 (have hh₀:=ac.hh;have yd:=ac.yd;have fee:=(Int.cast_le (R:=ℚ)).mpr ac.mass;push_cast at fee;obtain ⟨hh,_⟩:=row)
 (have h:=_d72 ac u6s 0 64 (by omega) (uB82 (by omega)) (by decide) le_rfl;unfold u6s at h;push_cast at h);linear_combination h

end ProximityPrize.SubmissionBinaryLower.T60
