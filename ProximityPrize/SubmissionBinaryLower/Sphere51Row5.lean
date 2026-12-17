import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row5:Valid51 128 gSpec45 ⟨283499765,401080688,170656455,222816180,684580250,13929985,23169683,1987761,0,0,823316606,1000000512,280186008,727258231,13797143⟩ 3741664:=by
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
    · linarith only [hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:392-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      linarith only [hh,hc,hL,hX,hi,hv0,hr,bi,vre,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,hv0,hr,bi,rb,vre,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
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
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,so,rp,uu,uk,hG,iv,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,so,rp,uu,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he0,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
    · have aux0:0≤K-2*v+i-u-58:=by clear * - b0 hv1a hv0 hp so hh ua um uv hG tq hcase iv he1a;first | omega | lia
      linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,rp,uu,hG,va,tq,ty,hcase,aux0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,bi,rp,hG,hw,va,re,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,hi,bi,rf,uu,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,bi,rp,rf,uu,uv,hw,va,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,hv1a,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,ua,hkw,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,ua,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,ua,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,hr,bi,so,rp,uu,hkw,hML,hMX,hg,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,rp,uu,hkw,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,rp,uu,hkw,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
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
      · linarith only [hh,hc,hX,hv0,b0,so,rp,hw,hwr,ext,iv,hg,tq,ty,tl,va0]
      · have aux0:0≤K-2*v+i-71:=by clear * - he1a so iv tq hwr ext hg hh b0;first | omega | lia
        have aux1:0≤r-e+2*i-116:=by clear * - ua hg so b0 ha hwr hp uu hv0 tq hi he1a ext hh;first | omega | lia
        have aux2:0≤r+e-2*v-2*u-116:=by clear * - uv so b0 um iv hp ua tq hg hi he0 ext hh hwr;first | omega | lia
        linarith only [hh,hc,hL,hX,hi,hv0,bi,rp,uu,hg,tq,ty,aux0,aux1,aux2]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux1:0≤r-w-v+2*i+76:=by clear * - b0 hv0 hi ext iv tq hwr so hg hh;first | omega | lia
        have aux2:0≤r+w-v-3*u-256:=by clear * - hwr va ua hg uv hh;first | omega | lia
        have aux3:0≤K-v+2*i-b-84:=by clear * - so bi tq hg hwr hv0 ha hi hh;first | omega | lia
        linarith only [hh,hc,hL,hv0,so,rp,uu,iv,hg,tq,ty,tx,aux1,aux2,aux3]
      · have aux0:0≤K-2*v+i-107:=by clear * - he1a hi hg hh h2r tq hv1 hwr hy3 iv;first | omega | lia
        have aux1:0≤r-e+2*i-86:=by clear * - ha hy3 hp hi he1a hh hg;first | omega | lia
        have aux2:0≤r+e-2*v-2*u-86:=by clear * - hp um hwr iv ha hi ru h2r ua h5 he0 hh uv hg hy3;first | omega | lia
        linarith only [hh,hc,hX,hv0,bi,rf,hy,iv,hg,tq,ty,tl,va0,aux0,aux1,aux2]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-2*v+i-139:=by clear * - tq he1a iv hi hh h2r hwr hv1 hg hy3;first | omega | lia
          have aux1:0≤r-e+2*i-86:=by clear * - ha hg hy3 hi he1a hp hh;first | omega | lia
          have aux2:0≤r+e-2*v-2*u-86:=by clear * - um h2r uv hg hwr h5 iv ua ru ha hp hi hy3 he0 hh;first | omega | lia
          linarith only [hh,hc,hL,hX,hv0,bi,rf,hy,iv,hg,tq,ty,va0,aux0,aux1,aux2]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he0,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
      · have aux1:0≤r+e-2*v-2*u-172:=by clear * - va hy3 ha hv0 ru hi h2r uv ua hwr h5 hg hp he1a iv um he0 hh;first | omega | lia
        have aux2:0≤r-w-3*v+i+170:=by clear * - hv1 hg hp hwr h2r hv1a h5 iv hi he1a hh hy3;first | omega | lia
        linarith only [hh,hL,hX,he1a,hi,hv0,bi,rf,uu,hg,cg,ty,limit,aux1,aux2]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hL,hX,he0,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,he0,hi,hv0,bi,so,rp,hy,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
