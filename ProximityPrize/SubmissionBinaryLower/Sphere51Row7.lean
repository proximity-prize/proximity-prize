import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row7:Valid51 256 gSpec45 ⟨342155905,489294509,208654102,268721426,831450210,18680093,27103528,2581464,0,0,999999998,1000000512,228499739,1491256827,16951450⟩ 4685183:=by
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
    · linarith only [hc,hi,hv0,hs,bi,rp,vre,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:819-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      have aux0:0≤4*w-8*e-341*v+39*i+ρ-478:=by clear * - hv1a he0 rf hh tq hi vrw rl hv3;first | omega | lia
      have aux1:0≤12*w-5*e-165*v+47*i+ρ-654:=by clear * - hv1a hw src rf hv3 hv0 hi he1a he0 vrw rl hh tq hp;first | omega | lia
      linarith only [hh,hc,hL,hX,hv0,hv1a,bi,uu,hw,vrw,tq,ty,ue,rf0]
    · linarith only [hh,hc,hL,hX,hv0,hr,bi,rb,hw,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,hv0,hr,bi,rb,hw,vrw,tq,ty,ui,ue]
    · linarith only [hh,hc,hL,hX,he1a,bi,rp,uv,uk,vk,vw,tq,ty,ui]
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
    · linarith only [hh,hc,hL,hX,hi,bi,so,rp,uu,uv,uk,hG,iv,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he0,hi,bi,so,rp,um,hG,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,bi,so,rp,um,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,hi,bi,rp,uu,hG,hw,re,iv,tq,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,hi,bi,rp,rf,uv,hw,va,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,iv,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he0,bi,so,rp,um,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,bi,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he0,bi,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,hr,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,va0]
      · linarith only [hh,hc,he0,hi,hr,bi,so,rp,ur,hkw,iv,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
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
      · linarith only [hh,hc,hX,hv0,b0,so,rp,uu,ua,hw,hwr,iv,hg,tq,ty,tl]
      · have aux0:0≤K+e-4*v+i-142:=by clear * - tq ha b0 hv1 iv ext hg va he0 hwr hp so hi hv1a he1a hh;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-232:=by clear * - iv hp um so hg tq ext ru va uv b0 hwr ha ua hv1a hv0 hi he1a he0 src hh;first | omega | lia
        linarith only [hh,hc,hL,hX,hi,hv0,bi,rp,uu,hwr,ext,hg,tq,ty,aux0,aux1]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,tq,ty,tl,tx]
      · have aux0:0≤K-2*v+i-167:=by clear * - tq ext iv he1a b0 hh so hg hwr;first | omega | lia
        have aux1:0≤r-e+2*i-180:=by clear * - hg hp ha b0 so hwr ua hv0 hi he1a uu tq hh ext;first | omega | lia
        have aux2:0≤r+e-2*v-2*u-180:=by clear * - so b0 iv hi he0 um ext hh hwr hg tq hp uv ua;first | omega | lia
        linarith only [hh,hc,hL,he0,hv0,bi,rp,uu,hg,tq,ty,tx,aux0,aux1,aux2]
      · have aux0:0≤K-3*v+i-214:=by clear * - he1a hi iv hg tq hwr va hh hv1 h2r hy3;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-172:=by clear * - hy3 uv hwr ua h2r ru va ha hp hg um hv0 hi he1a he0 iv hh;first | omega | lia
        linarith only [hh,hc,hX,he0,hi,hv0,bi,rf,uu,hg,tq,ty,tl,aux0,aux1]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-3*v+i-278:=by clear * - tq hg he1a hv1 hi hwr h2r hh hy3 iv va;first | omega | lia
          have aux1:0≤r+e-2*v-2*u-172:=by clear * - ua um ru ha hy3 hv0 hi he1a hwr uv he0 iv hp va hg h2r hh;first | omega | lia
          linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,rf,uu,hg,tq,ty,aux0,aux1]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he0,hi,bi,rf,hwr,h2r,hy3,iv,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit,tl]
      · linarith only [hh,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,he0,hi,b0,so,rp,h2r,hy,hy3,ext,hg,cg,ty,va0,tl,tx]
      · linarith only [hh,hL,hX,he0,hi,bi,rf,ua,hwr,h2r,hy3,iv,hg,cg,ty,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hi,hv0,bi,so,rp,ua,h2r,hy,ext,hg,cg,ty]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
