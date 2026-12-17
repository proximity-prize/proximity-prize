import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row4:Valid51 64 gSpec45 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745:=by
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
      have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      linarith only [hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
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
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,rp,rf,uv,hG,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,ua,hG,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
    · have aux0:0≤r+e-2*v-2*u-72:=by clear * - uv hG he1a ua va hcase src hp so iv tq hv0 ha he0 hh hi hv1a b0 um;first | omega | lia
      have aux1:0≤r+e-G-2*v-2*u-8:=by clear * - tq hG um so b0 hv1 iv ha uv ua hp hv1a hv0 hi he1a src he0 hstep hcase hh;first | omega | lia
      linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,tq,ty,aux0,aux1]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hi,bi,so,rp,uv,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,uu,hG,re,rh,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,hw,va,rh,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,hML,hMX,hg,ty,hcase,ku,ue,va0]
      · linarith only [hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he1a,hi,bi,rp,um,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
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
      · linarith only [hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
      · have aux0:0≤K+r-2*e-v+4*i-3*u-93:=by clear * - hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;first | omega | lia
        linarith only [hh,hc,hL,hX,he1a,hv0,hv1a,so,rp,uu,hwr,ext,hg,tq,ty,aux0]
      · linarith only [hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux0:0≤K-3*v+i-u-42:=by clear * - hh hi tq hg um hv0 hv1 ua iv uv so hp hv1a he1a src b0 hwr;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-46:=by clear * - hg iv so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;first | omega | lia
        linarith only [hh,hc,hL,he1a,hi,hv0,b0,rp,hwr,ext,hg,tq,ty,tx,aux0,aux1]
      · have aux0:0≤K-3*v+i-54:=by clear * - hi iv hv1 tq va hy3 hg h2r hwr hh he1a;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 ha hwr iv um hv0 ua hi he1a uv h2r he0 va hg hh hp;first | omega | lia
        linarith only [hh,hc,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,aux0,aux1]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-3*v+i-70:=by clear * - he1a hv1 hh va hwr hy3 h2r hg iv tq hi;first | omega | lia
          have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 um ha uv hp ua hv0 hi hwr h2r iv va he1a he0 hg hh;first | omega | lia
          linarith only [hh,hc,hL,hX,he1a,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,aux0,aux1]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
      · have aux1:0≤K+r-e-2*v+4*i-b-177:=by clear * - h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg iv;first | omega | lia
        have aux2:0≤K+r+e-4*v+2*i-b-2*u-177:=by clear * - hwr hp h2r uv bi hy3 hy um hg ha iv h5 hv0 hi he0 ua limit hh;first | omega | lia
        have aux3:0≤r-w-2*v+2*i-b+85:=by clear * - hwr hv1 h5 bi hg iv hv1a h2r hi hh;first | omega | lia
        have aux5:0≤2*r-2*e-24*v+10*i+ρ-178:=by clear * - limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;first | omega | lia
        linarith only [hh,hL,hX,he1a,hv0,rp,hwr,hy3,hg,cg,ty,limit,aux1,aux2,aux3,aux5]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]

theorem Point39.validSphere51row4a:Valid51 64 gSpec45 ⟨282128048,401454603,172828961,217398495,683582447,13389712,21335711,1494612,0,0,822121789,1000000512,274958687,392551183,14174660⟩ 3751177:=by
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
    · linarith only [hc,hi,hv0,hs,bi,rp,uu,vrw,tq,tl,tx,ty,ue]
    · have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
      have rf1:179-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
      linarith only [hh,hc,hL,hX,hv0,bi,ur,hw,vre,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,hi,hv0,hr,bi,rb,uu,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,ur,vre,vrw,tq,ty,ue]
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
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,so,rp,uu,uk,hG,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,so,rp,uv,hG,tq,ty,hcase]
    · have aux0:0≤r+e-2*v-2*u-72:=by clear * - uv hG he1a ua va hcase src hp so iv tq hv0 ha he0 hh hi hv1a b0 um;first | omega | lia
      have aux1:0≤r+e-G-2*v-2*u-8:=by clear * - tq hG um so b0 hv1 iv ha uv ua hp hv1a hv0 hi he1a src he0 hstep hcase hh;first | omega | lia
      linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,so,rp,uu,hG,tq,ty,aux1]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,so,rp,uv,hG,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,hi,bi,so,rp,uv,va,re,rh,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,rf,hw,va,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rp,rf,hw,va,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hi,hv1a,bi,so,rp,uv,hkw,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,hi,hv0,hr,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,ue,va0]
      · linarith only [hh,hc,hi,hr,bi,so,rp,ur,hkw,hrv,hg,tl,tx,ty,ku]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,hi,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,hi,hr,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase,ku]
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
      · linarith only [hh,hc,hX,he1a,hv0,b0,so,rp,hw,hwr,ext,hg,tq,ty,tl,va0]
      · have aux0:0≤K+r-2*e-v+4*i-3*u-93:=by clear * - hi ua hv0 b0 hwr ext va ha hp tq he1a um so hh hg uu;first | omega | lia
        linarith only [hh,hc,hL,hX,hv0,bi,so,rp,uu,hwr,ext,iv,hg,tq,ty,aux0]
      · linarith only [hh,hc,he1a,hi,hv0,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux0:0≤K-3*v+i-u-42:=by clear * - hh hi tq hg um hv0 hv1 ua iv uv so hp hv1a he1a src b0 hwr;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-46:=by clear * - hg iv so b0 hp ext ha tq hv0 hi he1a hwr he0 va hh uv um ua;first | omega | lia
        linarith only [hh,hc,hL,he1a,hi,hv0,rp,uu,hwr,ext,hg,tq,ty,tx,aux0,aux1]
      · have aux0:0≤K-3*v+i-54:=by clear * - hi iv hv1 tq va hy3 hg h2r hwr hh he1a;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 ha hwr iv um hv0 ua hi he1a uv h2r he0 va hg hh hp;first | omega | lia
        linarith only [hh,hc,hX,he1a,hi,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,tl,aux0]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-3*v+i-70:=by clear * - he1a hv1 hh va hwr hy3 h2r hg iv tq hi;first | omega | lia
          have aux1:0≤r+e-2*v-2*u-44:=by clear * - ru hy3 um ha uv hp ua hv0 hi hwr h2r iv va he1a he0 hg hh;first | omega | lia
          linarith only [hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rf,ua,hwr,hg,tq,ty,aux0]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit,tl]
      · have aux1:0≤K+r-e-2*v+4*i-b-177:=by clear * - h2r hy3 ha hwr hp bi hv0 limit hi h5 he1a he0 hh hg iv;first | omega | lia
        have aux2:0≤K+r+e-4*v+2*i-b-2*u-177:=by clear * - hwr hp h2r uv bi hy3 hy um hg ha iv h5 hv0 hi he0 ua limit hh;first | omega | lia
        have aux3:0≤r-w-2*v+2*i-b+85:=by clear * - hwr hv1 h5 bi hg iv hv1a h2r hi hh;first | omega | lia
        have aux5:0≤2*r-2*e-24*v+10*i+ρ-178:=by clear * - limit bi h5 b0 h2r ha hwr uv uu hv1a hv1 hg he1a rf he0 hy3 rp hh;first | omega | lia
        linarith only [hh,hL,hX,he1a,hv0,hwr,h5,hy3,hg,cg,ty,limit,aux1,aux2,aux3,aux5]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hL,hX,he1a,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he1a,hi,bi,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
