import ProximityPrize.SubmissionBinaryLower.Sphere51Facts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 7200
open Point39

theorem Point39.validSphere51row2:Valid51 32 gSpec45 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571:=by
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
    · obtain ⟨rf1,rf2⟩:=poleLow51 qn50 pd hw vrw ui tq hh
      linarith only [hh,hc,hL,hX,hi,hv0,bi,hw,vre,vrw,tq,ty,ue,rf1]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,hw,vre,vrw,tq,ty,ue]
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
    · linarith only [hh,hc,hL,hX,he1a,hi,hK,bi,rp,rf,uu,uv,hG,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,tq,ty,hcase]
    · have aux0:0≤K-2*v+i-15:=by clear * - hcase hh hv1a va hG tq so b0;first | omega | lia
      linarith only [hh,hc,hL,hX,he1a,hi,hv0,bi,rp,hG,va,tq,ty,hcase,va0,aux0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,hi,hv1a,b0,so,rp,uu,re,rh,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uu,hw,rh,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,hv1a,bi,rf,uv,hG,hw,tq,ty,hcase]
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
      · linarith only [hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
      · linarith only [hh,hc,he1a,hv1a,b0,so,rp,um,uv,hs3,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,hcase,ku,va0]
      · linarith only [hh,hc,hi,hv0,hs,bi,rp,hkw,vre,hg,tl,tx,ty,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
      · linarith only [hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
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
      · linarith only [hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
      · have aux0:0≤K-3*v+i-u-18:=by clear * - ua hp hwr src hv1a hv0 hv1 so uv iv hg b0 tq um hh he1a hi;first | omega | lia
        linarith only [hh,hc,hL,hX,he1a,hi,hv0,ha,bi,rp,uu,hwr,hg,tq,ty,aux0]
      · linarith only [hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
      · have aux0:0≤K-4*v+i-u-21:=by clear * - uv hv1 sv hh hg iv hi hv1a so ua tq hp hwr b0 he1a;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-24:=by clear * - uv ua so hg hp tq b0 hv1 ha iv hwr hv1a hv0 hi he1a src um he0 hh;first | omega | lia
        linarith only [hh,hc,hL,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,tx,aux0,aux1]
      · have aux0:0≤K-2*v+i-27:=by clear * - hh hg hwr h2r hy3 iv he1a hi tq hv1;first | omega | lia
        have aux1:0≤K+r-e-2*v+3*i-49:=by clear * - ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;first | omega | lia
        have aux5:0≤2*w-2*e-20*v+10*i+ρ-92:=by clear * - h5 hv1 tq iv h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;first | omega | lia
        linarith only [hh,hc,hX,he1a,hi,hv0,bi,hy3,hg,tq,ty,tl,va0,aux0,aux1,aux5]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-2*v+i-35:=by clear * - hv1 h2r hwr he1a hh hi hy3 iv hg tq;first | omega | lia
          have aux1:0≤r-e+2*i-22:=by clear * - h2r ha hg hwr hp hv0 hi he1a hh hy hy3;first | omega | lia
          linarith only [hh,hc,hL,hX,he1a,hv0,bi,rf,hy,hy3,hg,tq,ty,va0,aux0,aux1]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
      · have aux0:0≤K-3*v+i-46:=by clear * - uv hp hv1a h2r limit va iv hg hy3 hh hv1 uu he1a hwr hi;first | omega | lia
        have aux1:0≤K+r+e-5*v+i-2*u-90:=by clear * - bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr iv src hi he1a limit he0 uu hh uv hy;first | omega | lia
        have aux2:0≤r-w-3*v+i+42:=by clear * - h5 hp hv1 h2r va hy3 iv ha hv1a hi he1a hwr hg hh;first | omega | lia
        linarith only [hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,aux0,aux1,aux2]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
      · linarith only [hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
      · linarith only [hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]

theorem Point39.validSphere51row2a:Valid51 32 gSpec45 ⟨349914442,481586452,217925761,263344358,831500689,25658482,26399524,1678037,0,0,999999998,1000000512,74454015,831500693,16968031⟩ 4510719:=by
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
    · obtain ⟨rf1,rf2⟩:=poleLow51 qn50 pd hw vrw ui tq hh
      linarith only [hh,hc,hL,hX,hi,hv0,bi,uu,ur,vrw,tq,ty,ue,rf2]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,uu,ur,vrw,tq,ty,ue]
    · linarith only [hh,hc,hL,hX,hi,hv0,bi,rb,uu,ur,vrw,tq,ty,ue]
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
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,so,rp,uu,uk,hG,iv,ty,hcase]
    · linarith only [hh,hc,hL,hX,he0,hi,hv0,b0,so,rp,uu,hG,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,b0,so,rp,um,uv,hG,iv,tq,ty,hcase]
    · have aux0:0≤K-2*v+i-15:=by clear * - hcase hh hv1a va hG tq so b0;first | omega | lia
      linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,rp,hG,va,tq,ty,hcase,va0,aux0]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he1a,b0,so,rp,um,uv,hG,iv,ty,hcase,px]
    · have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
      linarith only [hh,hc,hL,hX,he0,hi,b0,rp,uu,hG,hw,re,iv,hcase,va0,px]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
    · linarith only [hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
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
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he1a,b0,so,rp,um,uv,hs3,iv,hL0,hX0,hg,tm,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,b0,so,rp,um,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hv0,b0,so,rp,uu,ua,hs3,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he1a,b0,so,rp,um,uv,hs3,iv,hg,tm,tl,tx,ty,hcase]
      · linarith only [hh,hc,he0,hi,hr,hs,b0,so,rp,uu,hs3,hML,hMX,hg,ty,hcase,va0]
      · linarith only [hh,hc,he0,hi,hr,b0,so,rp,ur,hs3,hrv,hg,tl,tx,ty]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hML,hMX,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,b0,so,rp,ur,hs3,hrv,hML,hMX,hg,cg,ty,hcase]
    · have ty:=hY0 (by clear * - hH hg;omega)
      rcases hM with hcase|hcase
      · linarith only [hh,he0,hi,hv0,b0,so,rp,uu,hs3,hL0,hML,hMX,hg,cg,ty,hcase,va0]
      · linarith only [hh,he0,hi,hr,b0,so,rp,ur,hs3,hrv,hML,hMX,hg,cg,ty,hcase]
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
      · have aux0:0≤K-3*v+i-u-18:=by clear * - ua hp hwr src hv1a hv0 hv1 so uv iv hg b0 tq um hh he1a hi;first | omega | lia
        linarith only [hh,hc,hL,hX,he0,hi,hv0,bi,rp,uu,ua,hwr,hg,tq,ty,aux0]
      · linarith only [hh,hc,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,tq,ty,tl,tx]
      · have aux0:0≤K-4*v+i-u-21:=by clear * - uv hv1 sv hh hg iv hi hv1a so ua tq hp hwr b0 he1a;first | omega | lia
        have aux1:0≤r+e-2*v-2*u-24:=by clear * - uv ua so hg hp tq b0 hv1 ha iv hwr hv1a hv0 hi he1a src um he0 hh;first | omega | lia
        linarith only [hh,hc,hL,he1a,hi,hv0,b0,so,rp,uu,hg,tq,ty,tx,aux1]
      · have aux0:0≤K-2*v+i-27:=by clear * - hh hg hwr h2r hy3 iv he1a hi tq hv1;first | omega | lia
        have aux1:0≤K+r-e-2*v+3*i-49:=by clear * - ha h2r hp hy3 hwr tq hg hv0 hi he1a he0 hh;first | omega | lia
        have aux5:0≤2*w-2*e-20*v+10*i+ρ-92:=by clear * - h5 hv1 tq iv h2r hwr hg ha hv1a hy3 hi rf rp he1a he0 hh;first | omega | lia
        have aux2:0≤K+r+e-4*v+i-2*u-49:=by clear * - h2r hwr h5 um uu ha iv uv hv0 ua hy3 hi he1a he0 hg tq hh hp;first | omega | lia
        have aux3:0≤r-w-2*v+i+21:=by clear * - iv hg hv1a hv1 hi h5 h2r hwr hh;first | omega | lia
        have aux4:0≤2*K+r-e-4*v+5*i-b-76:=by clear * - iv hg ha tq bi hp hv1 hv0 hi hy3 he1a he0 hh hwr h2r;first | omega | lia
        linarith only [hh,hc,hX,hv0,rf,uu,hg,tq,ty,tl,aux1,aux2,aux3,aux4,aux5]
      · rcases h7 hg tq0 with ⟨tq,ty⟩|tq
        · have aux0:0≤K-2*v+i-35:=by clear * - hv1 h2r hwr he1a hh hi hy3 iv hg tq;first | omega | lia
          have aux1:0≤r-e+2*i-22:=by clear * - h2r ha hg hwr hp hv0 hi he1a hh hy hy3;first | omega | lia
          linarith only [hh,hc,hL,hX,he0,hv0,bi,rf,ua,hwr,iv,hg,tq,ty,aux0,aux1]
        · have ty:=ty0
          linarith only [hh,hc,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
    · have ty:=hmt (by clear * - hg;omega)
      rcases hmt2 hg with limit|⟨limit,tl⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit,tl]
      · have aux0:0≤K-3*v+i-46:=by clear * - uv hp hv1a h2r limit va iv hg hy3 hh hv1 uu he1a hwr hi;first | omega | lia
        have aux1:0≤K+r+e-5*v+i-2*u-90:=by clear * - bi um b0 h5 hv1 hg ha h2r hp ua hv1a hy3 hv0 hwr iv src hi he1a limit he0 uu hh uv hy;first | omega | lia
        have aux2:0≤r-w-3*v+i+42:=by clear * - h5 hp hv1 h2r va hy3 iv ha hv1a hi he1a hwr hg hh;first | omega | lia
        linarith only [hh,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,cg,ty,limit,aux1,aux2]
    · have ty:=hmt (by clear * - hH hg;omega)
      rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,hL,hX,he0,hv0,b0,so,rp,uu,ua,hwr,ext,hg,cg,ty,limit]
      · linarith only [hh,he0,hi,hv0,b0,so,rp,ua,hy,ext,hg,cg,ty,limit,tl,tx]
      · linarith only [hh,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
    · have ty:=hmt (by clear * - hH hg;omega)
      linarith only [hh,hL,hX,he0,hi,b0,so,rp,ua,hwr,h2r,hy3,ext,hg,cg,ty]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
