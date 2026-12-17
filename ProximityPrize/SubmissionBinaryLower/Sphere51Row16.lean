import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row16:Valid51 0 gSpec45 ⟨292821341,707180859,165428815,417859371,999999996,22616943,50503191,14839965,0,0,999999998,1000005512,541751164,0,19219251⟩ 27087602:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
    unfold Point39.Zero45 at cost
    rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
    · linarith only [hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:1672-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      have rf3:13*H+32-204*i≤4*ρ+80*w:=by clear * - range hi hv0 hv1a rf0 rf1;omega
      linarith only [hc,hL,hX,he0,hv0,bi,um,vrw,tq,ty,ui,ue,rf3,rf1]
    · linarith only [hh,hc,hL,hX,hv1a,bi,rb,um,hw,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,he0,bi,rb,um,hw,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:512≤H:=by clear * - range;omega
    obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1 <;> by_cases v0:v=1 <;> omega
    have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
    unfold Point39.Far45 at hY
    rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩ <;> rcases hcase with hcase|hcase
    · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,bi,rp,rf,uu,uk,hG,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,ha,bi,so,rp,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,bi,so,rp,um,hG,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,ha,bi,so,rp,hG,tq,ty,hcase,va0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hv0,bi,so,rp,um,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,uu,hw,re,rh,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,bi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hv1a,bi,rf,um,uv,hG,hw,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:512≤H:=by clear * - range;omega
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1 <;> by_cases v0:v=1 <;> omega
    have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
    rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
    · rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩ <;> rcases hM with hcase|hcase
      · linarith only [hh,hc,he1a,hv0,hv1a,bi,so,rp,uu,hkw,hX0,hML,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hML,hMX,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,hv0,hv1a,ha,bi,so,rp,hkw,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hMX,hg,tm,tl,ty,hcase]
      · linarith only [hh,hc,he1a,hv0,ha,bi,so,rp,hkw,iv,hML,hg,tm,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv0,bi,so,rp,um,hkw,iv,hML,hMX,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,hv0,ha,bi,rp,ua,hkw,vre,iv,hML,hMX,hg,ty,hcase,ku]
      · linarith only [hh,hc,hv1a,bi,rp,um,uk,hkw,vre,hg,tl,tx,ty,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hv0,hv1a,ha,bi,so,rp,ua,hkw,hL0,hX0,hML,hg,cg,ty,hcase]
      · linarith only [hh,he1a,hv1a,bi,rp,um,hkw,hir,hML,hMX,hg,cg,ty,hcase,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hv0,hv1a,bi,so,rp,uu,hkw,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he1a,hv1a,bi,rp,um,hkw,hir,hML,hMX,hg,cg,ty,hcase,ku,ue]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
    have qn50:=q
    have pd:=paid
    obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
    rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
    rcases paid with ⟨rp,rf,rb,rl,ru⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have hh:512≤H:=by clear * - range;omega
    simp only [Main,gSpec45] at hmt ht
    obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
    have va:v≤a:=by clear * - va0 uu;omega
    rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
    · rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
      · linarith only [tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
      · linarith only [tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
      · linarith only [hh,hc,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
      · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,va0]
      · linarith only [hh,hc,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · linarith only [hh,hc,hL,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,tq,ty,tx,va0]
      · linarith only [hh,hc,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,tl,va0]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,va0]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
      · linarith only [hh,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hL,hX,he1a,hv0,hv1a,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,he1a,hv0,hv1a,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,he1a,hv0,hv1a,bi,rf,hwr,h2r,hy3,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he1a,hv0,hv1a,bi,rp,h2r,hy,hy3,ext,hg,cg,ty,va0]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
