import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row14:Valid51 512 gSpec45 ⟨372599650,1000001100,170221132,637600103,999999996,17826594,86367065,8881587,0,0, -2,1000005512, -1000000000,2372598550,29587461⟩ 41488998:=by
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
    · linarith only [hc,hi,hv0,hs,b0,rp,uu,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:1672-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      linarith only [hh,hc,hL,hX,he0,hv0,hv1a,b0,um,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,he0,hv0,hv1a,b0,rb,um,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,he0,hv0,hv1a,b0,rb,um,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,he1a,hv0,b0,rp,um,uk,vw,tq,ty,ui]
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
    · linarith only [hh,hc,hL,hX,hv0,hv1a,hK,b0,rf,uk,hG,iv,ty,hcase,rb2]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,so,rp,uu,ua,hG,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,so,rp,um,hG,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,so,rp,uu,ua,hG,iv,tq,ty,hcase]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hv0,b0,so,rp,um,hG,iv,tq,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,rp,uu,ua,hG,hw,re,hcase,px]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,rf,um,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,rf,ua,hG,hw,rG,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,rf,um,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hv0,b0,rf,ua,hG,hw,rG,iv,tq,ty,hcase]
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
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,ua,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,um,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,ua,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,um,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,ua,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,um,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,hr,hs,b0,rp,uu,ua,hkw,hML,hMX,hg,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,hr,hs,b0,rp,ur,hkw,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hv0,b0,so,rp,uu,ua,hs3,iv,hL0,hX0,hML,hg,cg,ty,hcase]
      · linarith only [hh,he0,hv0,hr,b0,rp,uk,hkw,iv,hML,hMX,hg,cg,ty,hcase,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hv0,b0,so,rp,uu,ua,hs3,iv,hL0,hX0,hML,hg,cg,ty,hcase]
      · linarith only [hh,he0,hv0,hr,hs,b0,rp,ur,hkw,iv,hML,hMX,hg,cg,ty,hcase]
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
      · linarith only [hh,hc,hX,hv0,b0,so,rp,ua,hw,hwr,ext,iv,hg,tq,ty,tl]
      · have aux0:0≤K-3*v+i-u-282:=by clear * - hv1a src tq hv0 he1a ua hv1 um so iv hh hi hwr b0 hp uv hg;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-462:=by clear * - um so va b0 ha iv ua hv0 tq hwr hi he1a hg ext he0 hp hh uv;first | omega | lia
        linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,rp,uu,hg,tq,ty,aux0,aux1]
      · linarith only [hh,hc,he0,hv0,ha,b0,rp,ua,hwr,ext,iv,hg,tq,ty,tl,tx]
      · have aux0:0≤K+e-4*v+i-334:=by clear * - he0 hv0 he1a b0 ha hwr hp hv1 tq hh so hg hi iv va;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-360:=by clear * - hp um va ru so src b0 hwr uv ha tq hv1a iv hv0 ext hi he1a ua he0 hg hh;first | omega | lia
        linarith only [hh,hc,hL,hi,hv0,b0,rp,uu,hwr,ext,hg,tq,ty,tx,aux0,aux1]
      · linarith only [hh,hc,hX,he0,hv0,ha,b0,rf,ua,hwr,hy3,iv,hg,tq,ty,tl]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · linarith only [hh,hc,hL,hX,he0,hv0,ha,b0,rf,ua,hwr,hy3,iv,hg,tq,ty]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he0,hv0,ha,b0,rf,ua,hwr,hy3,iv,hg,tq,ty]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,ha,b0,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
      · linarith only [hh,hX,he0,hv0,ha,b0,rp,ua,hwr,ext,iv,hg,cg,ty,limit,tl]
      · have aux0:0≤K-3*v+i-726:=by clear * - hy3 hv1a iv hg hi h2r hh he1a hv1 uu va hp uv limit hwr;first | omega | lia
        linarith only [hh,hL,hX,hv0,hv1a,ha,b0,rf,ua,hwr,hy3,iv,hg,cg,ty,aux0]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,ha,b0,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
      · linarith only [hh,hL,hX,he0,hv0,ha,b0,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
      · linarith only [hh,he0,hv0,ha,b0,rp,ua,hy3,ext,iv,hg,cg,ty,limit,tl,tx]
      · linarith only [hh,hL,hX,he0,hv0,ha,b0,rf,ua,hwr,hy3,iv,hg,cg,ty,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,hy,ext,hg,cg,ty]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
