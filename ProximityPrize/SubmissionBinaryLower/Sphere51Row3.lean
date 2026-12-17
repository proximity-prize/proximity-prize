import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row3:Valid51 64 gSpec45 ⟨302648490,429768625,191278992,233284613,732416911,23628138,22981039,1597035,0,47593980,958761190,1000000512,217479787,958761192,15174387⟩ 4008238:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:=range
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
    unfold Point39.Zero45 at cost
    rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
    · linarith only [hc,hi,hv0,hs,bi,hz,rp,uu,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      linarith only [hh,hc,hL,hX,he0,hv0,bi,hz,uu,ur,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,hz,rb,uu,ur,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,hr,bi,hz,rb,vre,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,hz,rp,uv,uk,vk,vw,tq,ty]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:=range
    obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1 <;> by_cases v0:v=1 <;> omega
    have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
    unfold Point39.Far45 at hY
    rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩ <;> rcases hcase with hcase|hcase
    · linarith only [hh,hc,hL,hX,hi,bi,so,hz,rp,uu,uv,uk,hG,iv,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,hz,rp,hG,va,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he0,hi,bi,so,hz,rp,uv,hG,iv,tq,ty,hcase]
    · have aux0:0≤K+e-2*v+i-30:=by clear * - ha hv0 hh so he0 iv b0 hG hp hcase hi tq;first | omega | lia
      linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,hz,rp,hG,va,tq,ty,hcase,va0,aux0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,hi,bi,so,hz,rp,um,uv,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,bi,so,hz,rp,hG,hw,va,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,hz,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,hz,rp,rf,hw,va,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,hz,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,hz,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:=range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1 <;> by_cases v0:v=1 <;> omega
    have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
    rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
    · rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩ <;> rcases hM with hcase|hcase
      · linarith only [hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,bi,so,hz,rp,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hr,bi,so,hz,rp,uu,hs3,hrv,hML,hMX,hg,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,hr,bi,so,hz,rp,ur,hs3,hrv,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,bi,so,hz,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,hz,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,bi,so,hz,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:=range
    simp only [Main,gSpec45] at hmt ht
    obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
    have va:v≤a:=by clear * - va0 uu;omega
    rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
    · rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
      · linarith only [tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
      · linarith only [tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
      · linarith only [hh,hc,hX,hv0,b0,so,hz,rp,hw,hwr,ext,iv,hg,tq,ty,tl,va0]
      · have aux0:0≤K-v+2*i-36:=by clear * - hh hi hv0 ha b0 so hwr tq hg;first | omega | lia
        have aux2:0≤r+w-v-3*u-128:=by clear * - uv ua hwr hg va hh;first | omega | lia
        have aux3:0≤K-v+2*i-b-36:=by clear * - tq hg ha hv0 hi hwr hh so bi;first | omega | lia
        linarith only [hh,hc,hL,hX,he0,ha,hz,rp,hwr,iv,va,hg,tq,ty,va0,aux0,aux3]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux0:0≤K-3*v+i-u-42:=by clear * - hg hv1a ua tq he1a uv hp hh hv1 um hv0 b0 hi iv hwr so src;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-46:=by clear * - iv ua ext tq so b0 hg um va ha hp uv hwr hv0 hi he1a he0 hh;first | omega | lia
        linarith only [hh,hc,hL,hi,hv0,bi,hz,rp,uu,hwr,ext,hg,tq,ty,tx,aux0,aux1]
      · have aux0:0≤K-3*v+i-54:=by clear * - hy3 tq va hv1 hg hwr h2r hh he1a hi iv;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-44:=by clear * - hp uv hy3 hwr ha hg ua um h2r hv0 hi he1a he0 va ru hh iv;first | omega | lia
        linarith only [hh,hc,hX,he0,hi,hv0,bi,hz,rf,uu,hg,tq,ty,tl,aux0,aux1]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-3*v+i-70:=by clear * - h2r hv1 hy3 hg iv va hi tq hwr hh he1a;first | omega | lia
          have aux1:0≤r+e-2*v-2*u-44:=by clear * - ua ha ru hwr h2r hv0 hi iv he1a hg he0 hy3 um hh hp va uv;first | omega | lia
          linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,hz,rf,uu,hg,tq,ty,aux0,aux1]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
      · linarith only [hh,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,hz,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,he0,hi,hv0,b0,so,hz,rp,hy,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,hi,bi,hz,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hi,hv0,bi,so,hz,rp,ua,h2r,hy,ext,cg,cg2,ty]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
