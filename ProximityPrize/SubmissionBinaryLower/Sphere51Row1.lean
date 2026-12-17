import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row1:Valid51 32 gSpec45 ⟨340618895,488305001,203443023,292089505,828923691,38256099,39783251,791563,0,0,999999998,1000000512,0,1609452539,14509105⟩ 6332479:=by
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
    · linarith only [hc,hi,hv0,hs,rp,vre,vrw,tq,tl,tx,ty,ue]
    · obtain ⟨rf1,rf2⟩:=poleLow51 qn50 pd hw vrw ui tq hh
      linarith only [hh,hc,hL,hX,hi,hv0,hw,vre,vrw,tq,ty,ue,rf2]
    · linarith only [hh,hc,hL,hX,hi,hv0,rb,hw,vre,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,rb,hw,vre,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,he1a,hi,rp,uv,uk,vk,vw,tq,ty]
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
    · linarith only [hh,hc,hL,hX,hi,hK,b0,so,rp,uv,uk,hG,iv,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he0,hi,b0,so,rp,um,hG,iv,tq,ty,hcase]
    · have aux0:0≤K+e-3*v+i-u-15:=by clear * - he0 um hG iv hcase uv hh tq hv0 so va b0 hi hp ua;first | omega | lia
      linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,va,tq,ty,hcase,aux0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,b0,so,rp,uv,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,b0,rp,uu,hG,hw,re,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,hi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,b0,rp,uu,hw,re,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,hi,rf,um,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,hv1a,b0,rp,uu,hw,re,iv,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,b0,so,rp,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,b0,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,b0,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hr,rp,uu,uk,hs3,hML,hMX,hg,ty,hcase,ku,va0]
      · linarith only [hh,hc,he0,hi,hr,b0,so,rp,ur,hkw,iv,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,rp,ur,hs3,hrv,hML,hMX,hg,cg,ty,hcase,ku]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,rp,ur,hs3,hrv,hML,hMX,hg,cg,ty,hcase,ku]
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
      · have aux0:0≤K-3*v+i-u-18:=by clear * - tq hv1 hh b0 um iv ua uv hi hp he1a so hv0 hv1a hwr hg src;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-30:=by clear * - hwr ua hg so uv b0 ext hp ha va hv0 um hi tq he1a iv he0 hh;first | omega | lia
        linarith only [hh,hc,hL,hX,he0,hi,hv0,rp,uu,hg,tq,ty,aux0,aux1]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux0:0≤K-4*v+i-u-21:=by clear * - tq iv hh he1a hwr uv hi b0 hg ua hv1a hv1 so hp sv;first | omega | lia
        have aux1:0≤K+e-4*v+i-22:=by clear * - so b0 tq hv1 ha va hv0 hi hg he1a he0 hp hh hwr iv;first | omega | lia
        have aux2:0≤r+e-2*v-2*u-24:=by clear * - so b0 hwr hp uv ua tq iv hg hi hh;first | omega | lia
        linarith only [hh,hc,hL,hi,hv0,rp,uu,hg,tq,ty,tx,aux0,aux1,aux2]
      · have aux0:0≤K-2*v+i-27:=by clear * - tq hy3 h2r iv hg hi hh hwr he1a hv1;first | omega | lia
        have aux1:0≤K+r+e-4*v+i-2*u-49:=by clear * - ha iv hg hv0 h2r hi tq ru ua he1a uv um he0 hwr hh hy3 hp uu;first | omega | lia
        have aux2:0≤r-w-2*v+i+21:=by clear * - h2r hwr hv1a hv1 h5 iv hi hg hh;first | omega | lia
        linarith only [hh,hc,hX,he0,hi,hv0,rf,uu,hg,ty,tl,aux0,aux1,aux2]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-2*v+i-35:=by clear * - hy3 he1a hg hv1 hwr hi tq iv h2r hh;first | omega | lia
          have aux1:0≤r-e+2*i-22:=by clear * - hy3 ha hi he1a hg hh hp;first | omega | lia
          have aux2:0≤r+e-2*v-2*u-22:=by clear * - ha um hwr h5 ru hi hy3 he0 hp uv h2r iv hg ua hh;first | omega | lia
          linarith only [hh,hc,hL,hX,he0,hv0,rf,uu,hg,tq,ty,aux0,aux1,aux2]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he0,hi,rf,ua,hwr,h2r,hy3,iv,hg,tq,ty]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he0,hv0,b0,so,rp,uu,hwr,ext,hg,cg,ty,va0,limit,tl]
      · have aux0:0≤K-3*v+i-46:=by clear * - hi hh limit hp hy3 hv1 h2r hwr hv1a he1a uv iv va hg uu;first | omega | lia
        have aux1:0≤K+r+e-5*v+i-2*u-90:=by clear * - bi hy um b0 hg uv ua limit h5 ha hv1 hv1a hv0 hi uu h2r iv hp hy3 src he1a he0 hwr hh;first | omega | lia
        have aux2:0≤r-w-3*v+i+42:=by clear * - hg hwr h5 iv hv1 hp va ha hv1a hy3 hi he1a h2r hh;first | omega | lia
        linarith only [hh,hL,hX,he0,hi,hv0,rp,uu,hg,cg,ty,aux0,aux1,aux2]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,ua,hwr,ext,iv,hg,cg,ty,limit]
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,he0,hi,hv0,b0,so,rp,h2r,hy,ext,hg,cg,ty,va0,tl,tx]
      · linarith only [hh,hL,hX,he0,hi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hi,hv0,b0,so,rp,ua,h2r,hy,ext,cg,cg2,ty]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
