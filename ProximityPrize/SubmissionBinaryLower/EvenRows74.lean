import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x2010482c930a30821a87218534e5a0649ec5ad222201e1c1a18161412100e0c0a08e
private def _h1:=0x203d841cc28a40c4104e68e440eb320b2526a867209ee2223432301e2e142c2a00282610240a090
private def _h2:=0x164040209051263d61a4208e320a69c660a85ad22236301e1c1a2e142a00100c0a08e
private def _h3:=0x424101833c8834928ec0d0104411a62ce32855a09ce2221e46443442401816142a28100a08f
private def _h4:=0x1043ce5b0930201868bcc4a6e354104310eb10a7345420a10222605e32562e5c4a2c2a02105248240a091
private def _h5:=0x1868b8c50a6040188209cd1c892d043d05b0939ab5ee2226432562e622c2a0226105248240a090
private def _h6:=0x1033cc5ac9282019a8bcc426e352104310ea10873053a0a1022260663432562e5c4a2c2a021052240a091
private def _h7:=0xc30c48bcc48a5040104e68e4413371aa2d842cf39264120f222646c32562e6a622c2a02261068240a091
private def _h8:=0x32c348280802047120e24c60cb226c34e7b4e50a55ef22272207034321c6e6a042c0212100c0b0
private def _h9:=0x1069272ca08081869082208721a81967b0e50a65ce222762034321c2e142c7410520c0a08f
private def _ha:=0x407b483985148188209cb1c881d6a24c6a466209cd222303432562e2c2a02282610240a08f
private def _hb:=0x834931644d469cf602010432d149851463b8208685ef222467220366c781c6a046202260c0a090
private def _hc:=0xcc41c49c10164452619359a83da104310ef10672852a0a102227a7220366c32786a04622c0210240a091
private def _hd:=0xc3458624530200c4104e68e44170792a2ce410d59ee60f222762032782e14622c7426105248240a091
private def _he:=0x40104310e43982a0c28c32d6498f69073549b9033e713dc8c92e422663032562e5c2c2a02261048240a090
private def _hf:=0x6219a08115988148104e60e438ef79064dc6a4b51254120f2227c703632782e6a622c2a022610240a091
private def _hg:=0x558200d2104e60e430e851e52d0490611a75ac2223282803e562e2c2a0210480a08e
private def _hh:=0x204794b492449e6ac300c10548b8c38a81d873443043610222884e86845a6e564c4a2c2a02105248251
private def _hi:=0x61a4f45c62054862040104e68e4392b590c3cc495381aa412302229894648684566a54622c2a021068240a092
private def _hj:=0x40104770821908a8c2a4b14e73d069262c66a4f635c4f4ae260f422a6a47220a2785a6e5404623802100a091
private def _hk:=0xc345e621270a90c4080209cd1c87256a218798929ab4120f22264a286845a5654622c2a021068240a091
private def _hl:=0x41a494b124934e7ac65228308298771cf1060802086c610222a6ae721c7c36a2785a54046238020a091
private def _hm:=0xc2088b48c345e61d270a81d842cf29243547344304061022260b6b4b2845a564c4a382a02489c240b1
private def _hn:=0xc10dc0a51818549e29d069262c43ac851e34e26a0201cc10881a52222bc64b61c72b4b8846e6a4c0462382a02680b3
private def _ho:=0x1821b81410449e6a4c10a741a498b18ea3982142030d920d6b96f422be1c72b4b8aa5a6e5404382a0228680b1
private def _hp:=0x8087a0d24e590370e55aac1a483ca308d48413982196220f222423e72b4b2aa5a4c04382a0228480a091
private def _hq:=0x200d830917987148104e68e430f071283525ac851e54120f2ca641e321c182e1614622c2a2610680a091
private def _hr:=0x184111041868b8c3a4f1509b4d496b1d47304304540f2dc4e6632562e5c4c4a2c1052489c249b0
private def _hs:=0xc10dc09d069252c43956aa1278d27986350730420404120f2cab61c72b4b8b2845a6e4c04382a02680b1
private def _ht:=0x1030c2ab8b48ed39e2202090179cc2a4a24c32cd62444236fad0c84e4caf0ee845a6e4cec2c2a0212105248240b1
private def _hu:=0x180108c2454611258a61d0aa4b290746b2f24eeeb2844cec4a52489c24c
private def _hv:=0x6194c4204a9171890c2088829e72cc9bcd58401e2210e68a86523010c726c4e33086a044a2c2a022810489c240b3
private def _hw:=0xc329483c9416545861d371a90c2088200f010872c531ed6313010c72e6207833086a04622c0210489c240b2
private def _hx:=0xc3298840949674dc6a830822080410729cd15062cf7a068c4fd2fed0d050076205e33082e5c142c74261052489c240b2
private def _hy:=0x186530b59264de6a4308220807b8838e439a2a0c5206844fd2fed0af500e0303308562e5c2c2a022610489c240b1
private def _hz:=0xc3292834938ef2c88a8c326b3500b8411d014a7b020061631300d446ce72206c79086a04622c02480c240b2
private def _hA:=0xce292834939644d66a0f60200828a8c30a31de74042862631300d8463672206c79086a0462380226240a092
private def _hB:=0xc22928349302e080591280ef0c220ce50a530e9acd41ec631300507ace72206c33086a4c042c021048240b2
private def _hC:=0xcf2900b9061252c69a8d38ed08018441229308940531eb6313005836ced672206c79086a5404620210240b2
private def _hD:=0xc429683c94861044100418e52cc8b0c426d354740539ee631300d472206c79086a04622c0210480c9c240b2
private def _hE:=0x2f0c2324a420d24c58d359a73d8101151851443b8e8084631300d8d0d672206c786f086a0462380226240b2
private def _hF:=0xc2088f69051868bcc3a501509b8d496b1d47304304441025060663032562e5c4c4a2c2a10489c249b1
private def _hG:=0xc22965a8929033cc93cd60600428c0c40a91da738438446313004e8886845b08564c4a2c2a021052489c252
private def _hH:=0x30822196529081282ca2b886984492798d604039e21d848ec1940b07050072b4b8845a6f084c04382a0228109c240b2
private def _hI:=0x40104310e3398298b490b3ca9389218845a31cd52c5c44168f81a0f51e30be9286845a564c622c2a0210240a091
private def _hJ:=0x7b88220f24e58c780a93942143084110266a2b30c930d420a3031eb0727c36a27886aa5a04622ca80210240b2
private def _hK:=0x3dc418b50ec39a21c308411826122f310924929ab615f5f78c08e51e607e86845a564c4a2c2a02281048240b1
private def _hL:=0xce45e61d268a8040188209cc1c861d69216794921aa4120f31e6436a286845a5654622c2a0210240a091
private def _hM:=0x40188208e539c2a15796a21879c6192645a625381ab40d1f21876b89051e70eec478846aec622c2a02105268240a092
private def _hN:=0x1031848b4c48253ce5b09326f354100308eb1087385420a1032866324e562e5c4a2c2a0228105248240b1
private def _hO:=0x45a304c38232087983520f250595270a91d8100411ab610328728a4eaa5a6e54044a2a02281210480b1
private def _hP:=0x6122f310090829e61541847696c41c4a420083356741c3470ac32ac8f0528f04e76b2845a4c144a2c2a28121048240b2
private def _hQ:=0x6104430d17187208795280a91d85ad0692835473c43040631328f2f44e76b2845a4c144a382a28489c240b2
private def _hR:=0xc245a620119043cc940d5a0f252594550ec39c21c20061631328f8f6f44eaa5a54044a382a022812489c0b2
private def _hS:=0x2020a93c552b02d23b0e6887082188f320e25030cd5b5de5aae2630528eac276b4aa5a54e814382a2810489c0a092
private def _hT:=0x100510211c8b1d2430a698b39cc29032834a09ac21a18161412100e0c0a0806040200e
private def _hU:=0x308c59a42ce2b47510538c48c460402901a410a09ce21a403e383c12100e1e2a0c08320200f
private def _hV:=0x308c68a534c5a4760400d608441907390490a5209ce21a2c3c12100e1e2a0c280826320200f
private def _hW:=0x501830543a44090438c488d29672903303584d611ce21a4a1412482e100e1e0c1c28080604f
private def _hX:=0x20165246324c58ac204084739a4394234a30685ce21a306c241814122e60582a5e560200f
private def _hY:=0x598818400423a4d620b330921cb28e23435208ed4bbaeb84c41a302c18122e7060582a5e56720200f
private def _hZ:=0x6598d14a1a8200211c8c1d0238e5a0921a6292a19cd21a2c16881260581e2a285e26560200f
private def _h00:=0x141831581a4258e46866510038a598911a428ea19cd21a16444c88124860581e2a0a5e2656f
private def _h01:=0x2c440cd30c030e38454085488292245a16906a582a329
private def _h02:=0x400b08c530e298710244672246c14209e9c58568
private def _h03:=0x201022c831cc40a91ca0984506146a2aea6aa14209c5826565c00b
private def _h04:=0x200ca316188560211d05a4839c434c48c46945611ce21ab2a6aa149eb09c70601e5e5c0200f
private def _h05:=0x184628558402da084741073886989188c28a1a5221ce21a82b2b47e129e9c70601e08720200f
private def _h06:=0x4006216730a29870823447284a4aa14209e9c568
private def _h07:=0xc20d6100108e415a59c851c63186a492948488762fae98d06d41aaea2129c7060581e5e2656720200f
private def _h08:=0x61189154698919cd2085b07388b080514340215ce21a1882b2c09812be7060bc08720200f
private def _h09:=0x38e400b08c53102987102446827822a014209e9c581e9
private def _h0a:=0x919cd208308c40a92d6398451ac080514338215ce21a18c682b2c22c12be60bc08720200f
private def _h0b:=0x608283062a8d312239a410b60e7116514348405ce21a1882b26e1220be7060bc0a087202f
private def _h0c:=0x3008096230e298718254872246c209e9c5856328
private def _h0d:=0x20103184594c40a91cc09c4506148a2aed4d8209c582656325c00b
private def _h0e:=0x400d4084718cb15a5a4841c531869c92146611dbbf726c04d41ab2ac88129e9c70601e5e26560200f
private def _h0f:=0xcb0d4100108e315a598849c53186a092147488762fae98d04d41aaea688129c7060581e5e26560200f
private def _h0g:=0x192628558402da084739063866949108c2881a1221ce21a82b2b47e88129e9c70601e080200f
private def _h0h:=0x3008096730c29471024467284a8a4209e9c56328
private def _h0i:=0x19462c568400d208472305594841c434e48ca3209cd21acaae3888129c7060581e5e260200f
private def _h0j:=0x1a8260291c029c6596820c608e19a5242511a287cd73609cd41ab24a8812489eb09c70601e1c5e26f
private def _h0k:=0x304c60292062b4300e82ce710d312211651425209ce21af434b24c48b09c70601e1c5e325cf
private def _h0l:=0x1398120470c561a52405b47308b0d0128a3389a192d21a82f6b24c881248be70601e1c0a08f
private def _h0m:=0xc92da1a0138e5316821c131868c90142116129621cd21a822cb24c8812489eb09c70601e08f
private def _h0n:=0x202300c38a62d038c12085448284966ce8f89c0656329
private def _h0o:=0x19062c5616d04c394821c1346480451420ce125221ce21a82b67eb24c8812489e9c70601e08f
private def _h0p:=0xc90d009c250e11565b4831c331869491144488762fae98d00d41a84a2e84c8812489c70601e5e2656f
private def _h0q:=0x320c5826202708561a42405b47288a28619c24a09ce21a826e38b24c881248be70601e1c08f
private def _h0r:=0x3490b2da100108e541ee20ca3186984112328aa19cd21a84385488feb09c70601e5e260200f
private def _h0s:=0x1008116535431cc40e404c2ac4486146b2dc6216241420582a26565c00c
private def _h0t:=0xa46098b15a1a8200e460e811c62ce490d2948411cd30094162c122060581e2a5e26567202f
private def _h0u:=0x6498d14a428138e62c4484459cc2881a020208e95cb64b86d5002c18306a884e202e7060582a5e02f
private def _h0v:=0x8182b0c25b472a93630d4040108718928c228ea19cd300846c20b09c70601e5e2656725c02f
private def _h0w:=0x2020a8b28cc1ca945c431a69c3584010448ca32229cd300e48812209e9c7060581e5e265602f
private def _h0x:=0x521a8200e215a32cb418c34c41ce212328ab8a761830a2d02d500b2ac8812209e9c70601e5e265602f
private def _h0y:=0xc93142ac1396d1cc414e11a4242230a1868080819ce30082b2c0988812209e9c70601e0802f
private def _h0z:=0x23902182590c50a91ca0984406046a23516af06f89c582656325cb
private def _h0A:=0x808602da0a472a0f630d304b104710918ca28aa19cd300846c4c8848b09c70601e5e26565cf
private def _h0B:=0x80428340211ce598c69a511648c649cc288e19dc3f92cc04d500a018b26a88feb09c70605e260200f
namespace ProximityPrize.SubmissionBinaryLower.T60
structure HullMoving74 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ):Prop where
 h0:0 <= i
 h1:0 <= b
 h2:0 <= i-b
 h3:0 <= v
 h4:0 <= -i-v+1
 h5:0 <= i+k
 h6:0 <= r
 h7:0 <= e
 h8:0 <= -e+1
 h9:0 <= a
 h10:0 <= 6*i+4*k+r-2*w
 h11:0 <= 3*i-b-4*v+2*k-w
 h12:0 <= i+f
 h13:0 <= r-f
 h14:0 <= i-a+2*f+1
 h15:0 <= G
 h16:0 <= -c+G
 h17:0 <= c-G+32
 h18:0 <= a-2*aa
 h19:0 <= -a+2*aa+1
 h20:0 <= k-r+w-16*q
 h21:0 <= -k+r-w+16*q
 h22:0 <= -e+f-2*ff
 h23:0 <= e-f+2*ff
 h24:0 <= c-64*gg
 h25:0 <= -c+64*gg
 h26:0 <= G-32*z
 h27:0 <= -G+32*z
 h28:0 <= r-f-2*d
 h29:0 <= -r+f+2*d
 h30:0 <= t
 h31:0 <= t-2*tt
 h32:0 <= -t+2*tt
 h33:0 <= w-a-G+f+t+1
 vt:(0 <= -v) \/ (0 <= v-1 /\ 0 <= -v+1 /\ 0 <= a-1 /\ 0 <= -a+1 /\ 0 <= 2*k-w-4 /\ 0 <= r-1)
 br:((0 <= G /\ 0 <= -G /\ 0 <= j /\ 0 <= -j /\ 0 <= 2*i-2*w+a /\ 0 <= -i-e+1 /\ 0 <= i+r-w /\ 0 <= i+r-e-w) /\ ((0 <= w) \/ (0 <= k+w)) /\ ((0 <= -v) \/ (0 <= -e /\ 0 <= r-2 /\ 0 <= -w)) /\ ((0 <= -v) \/ (0 <= w) \/ (0 <= k+w-1))) \/ (0 <= G-32 /\ 0 <= -e+j /\ 0 <= e-j /\ 0 <= -i-v+e /\ 0 <= t-d+1 /\ 0 <= i+r-w) \/ (0 <= G-32 /\ 0 <= -e+j /\ 0 <= e-j /\ 0 <= -i-v+e /\ 0 <= t-d+1 /\ 0 <= -i-r+w-1 /\ 0 <= r+w-a-2*G /\ 0 <= -r-w+a+2*G /\ 0 <= i-4*v+2*r-w /\ 0 <= 5*i+4*r-2*e-5*w+4*G+2)
theorem PointEven74.uAA1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)) :
 HullMoving74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) (t/2) 0 (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - fst;omega
 .clear * - fst;omega
 .clear * - fst;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - three; omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩ | ⟨hg,hj,hie,hl | hh⟩
 .left
  refine ⟨?_,hneg.imp_right (by omega),?_,?_⟩
  .clear * - hz hj ha hie hw hew base;omega
  .clear * - h3;omega
  .clear * - h3;omega
 .right;left
  clear * - hg hj hie hl h
  omega
 right;right
 clear * - hg hj hie hh h
 omega
structure HullFlat74 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ):Prop where
 h0:0 <= i
 h1:0 <= b
 h2:0 <= i-b
 h3:0 <= v
 h4:0 <= -i-v+1
 h5:0 <= i+k
 h6:0 <= r
 h7:0 <= e
 h8:0 <= -e+1
 h9:0 <= a
 h10:0 <= 6*i+4*k+r-2*w
 h11:0 <= 3*i-b-4*v+2*k-w
 h12:0 <= i+f
 h13:0 <= r-f
 h14:0 <= i-a+2*f+1
 h15:0 <= G
 h16:0 <= -c+G
 h17:0 <= c-G+32
 h18:0 <= a-2*aa
 h19:0 <= -a+2*aa+1
 h20:0 <= k-r+w-16*q
 h21:0 <= -k+r-w+16*q
 h22:0 <= -e+f-2*ff
 h23:0 <= e-f+2*ff
 h24:0 <= c-64*gg
 h25:0 <= -c+64*gg
 h26:0 <= G-32*z
 h27:0 <= -G+32*z
 h28:0 <= r-f-2*d
 h29:0 <= -r+f+2*d
 h30:0 <= -r-w+a-2*u
 h31:0 <= r+w-a+2*u
 h32:0 <= r-f-4*tt
 h33:0 <= -r+f+4*tt
 h34:0 <= -a+t+2*aa
 h35:0 <= a-t-2*aa
 vt:(0 <= -v) \/ (0 <= v-1 /\ 0 <= -v+1 /\ 0 <= a-1 /\ 0 <= -a+1 /\ 0 <= 2*k-w-4 /\ 0 <= r-1)
 br:((0 <= G /\ 0 <= -G /\ 0 <= j /\ 0 <= -j /\ 0 <= 2*i-2*w+a /\ 0 <= -i-e+1 /\ 0 <= i+r-w /\ 0 <= i+r-e-w) /\ ((0 <= w) \/ (0 <= k+w)) /\ ((0 <= -v) \/ (0 <= -e /\ 0 <= r-2 /\ 0 <= -w)) /\ ((0 <= -v) \/ (0 <= w) \/ (0 <= k+w-1))) \/ (0 <= G-32 /\ 0 <= -e+j /\ 0 <= e-j /\ 0 <= -i-v+e /\ 0 <= i+r-w) \/ (0 <= G-32 /\ 0 <= -e+j /\ 0 <= e-j /\ 0 <= -i-v+e /\ 0 <= -i-r+w-1 /\ 0 <= r+w-a-2*G /\ 0 <= -r-w+a+2*G /\ 0 <= i-4*v+2*r-w /\ 0 <= 5*i+4*r-2*e-5*w+4*G+2)
theorem PointEven74.uCN5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0 /\ (r-f)%4=0 /\ t=a%2) :
 HullFlat74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) ((r-f)/4) ((a-w-r)/2) (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - base;omega
 .clear * - fst;omega
 .clear * - fst;omega
 .clear * - fst;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - ords fst h;omega
 .clear * - three; omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩ | ⟨hg,hj,hie,hl | hh⟩
 .left
  refine ⟨?_,hneg.imp_right (by omega),?_,?_⟩
  .clear * - hz hj ha hie hw hew base;omega
  .clear * - h3;omega
  .clear * - h3;omega
 .right;left
  clear * - hg hj hie hl h
  omega
 right;right
 clear * - hg hj hie hh h
 omega
noncomputable section EvenPeel77
private structure V4 (α : Type) where
  a : α
  b : α
  c : α
  d : α
private def v4G {α : Type} (v : V4 α) (k : Nat) : α :=
  @Nat.casesOn (fun _ => α) k v.a fun k =>
  @Nat.casesOn (fun _ => α) k v.b fun k =>
  @Nat.casesOn (fun _ => α) k v.c fun _ => v.d
private def v4A {α : Type} (f : α -> Bool) (v : V4 α) : Bool :=
  f v.a && f v.b && f v.c && f v.d
private abbrev V64 (α : Type) := V4 (V4 (V4 α))
private abbrev V256 (α : Type) := V4 (V64 α)
private def v64G {α : Type} (v : V64 α) (k : Nat) : α :=
  v4G (v4G (v4G v (Nat.shiftRight k 4)) (Nat.land (Nat.shiftRight k 2) 3)) (Nat.land k 3)
private def v256G {α : Type} (v : V256 α) (k : Nat) : α :=
  v4G (v4G (v4G (v4G v (Nat.shiftRight k 6)) (Nat.land (Nat.shiftRight k 4) 3)) (Nat.land (Nat.shiftRight k 2) 3)) (Nat.land k 3)
private def v64A {α : Type} (f : α -> Bool) (v : V64 α) : Bool :=
  v4A (v4A (v4A f)) v
private def epNELGAux {α : Type} (c0 : α) : List α -> Nat -> α
  | [], _ => c0
  | x :: xs, k => @Nat.casesOn (fun _ => α) k x (fun j => epNELGAux c0 xs j)
private def epNELG {α : Type} (c0 : α) (rest : List α) (k : Nat) : α :=
  @Nat.casesOn (fun _ => α) k c0 (fun j => epNELGAux c0 rest j)
private def epGetC (c0 : V64 Nat) (rest : List (V64 Nat)) (i : Nat) : Nat :=
  v64G (epNELG c0 rest (Nat.shiftRight i 6)) (Nat.land i 63)
private def epForceL (x : Nat) (f : Nat -> List FQ.R) : List FQ.R :=
  @Nat.rec (fun _ => List FQ.R) (f 0) (fun m _ => f (Nat.succ m)) x
private def epForceR (x : Nat) (f : Nat -> FQ.R) : FQ.R :=
  @Nat.rec (fun _ => FQ.R) (f 0) (fun m _ => f (Nat.succ m)) x
private def epGetR256 (arr : V256 FQ.R) (k : Nat) : FQ.R :=
  epForceR k (v256G arr)
private def epDecRowsAux (arr : V256 FQ.R) : Nat -> Nat -> List FQ.R :=
  @Nat.rec (fun _ => Nat -> List FQ.R) (fun _ => [])
    (fun _ ih u => epGetR256 arr (Nat.land u 255) :: epForceL (Nat.shiftRight u 8) ih)
private def epDecRows (arr : V256 FQ.R) (u : Nat) : List FQ.R :=
  epForceL u fun v => epForceL (Nat.shiftRight v 5) (epDecRowsAux arr (Nat.land v 31))
private def epPcode (u : Nat) : Nat :=
  Nat.shiftRight u (Nat.add 5 (Nat.mul 8 (Nat.land u 31)))
private structure EP3 where
  p : Nat
  n : Nat
  r : Nat
private def epForce (x : Nat) (f : Nat -> Bool) : Bool :=
  @Nat.rec (fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x
private def epRowK (r : FQ.R) (f : FQ.R -> Bool) : Bool :=
  @FQ.R.casesOn (fun _ => Bool) r
    (fun a b => f (.le a b))
    (fun a b => f (.lt a b))
    (fun a b => f (.ge a b))
    (fun a b => f (.gt a b))
    (fun a b => f (.eq a b))
private def epDiff (x y : Nat) : Nat :=
  Nat.add (Nat.sub x y) (Nat.sub y x)
private def epAdd (a b : EP3) : EP3 :=
  @EP3.casesOn (fun _ => EP3) a fun ap an ar =>
  @EP3.casesOn (fun _ => EP3) b fun bp bn br =>
    ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩
private def epSub (a b : EP3) : EP3 :=
  @EP3.casesOn (fun _ => EP3) a fun ap an ar =>
  @EP3.casesOn (fun _ => EP3) b fun bp bn br =>
    ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩
private def epMul (c : Int) (a : EP3) : EP3 :=
  @Int.casesOn (fun _ => EP3) c
    (fun k => @EP3.casesOn (fun _ => EP3) a fun ap an ar => ⟨Nat.mul k ap, Nat.mul k an, Nat.mul k ar⟩)
    (fun k => let m := Nat.add k 1; @EP3.casesOn (fun _ => EP3) a fun ap an ar => ⟨Nat.mul m an, Nat.mul m ap, Nat.mul m ar⟩)
private def epEncE : FQ.E -> EP3 :=
  @FQ.E.rec (fun _ => EP3)
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul (Nat.add i 1) 48), 0, 1⟩)
    (fun c => @Int.casesOn (fun _ => EP3) c
      (fun k => ⟨k, 0, k⟩)
      (fun k => let m := Nat.add k 1; ⟨0, m, m⟩))
    (fun _ _ ia ib => epAdd ia ib)
    (fun _ _ ia ib => epSub ia ib)
    (fun c _ ia => epMul c ia)
    (fun _ c ia => epMul c ia)
    (fun _ ia => @EP3.casesOn (fun _ => EP3) ia fun ap an ar => ⟨an, ap, ar⟩)
private def epAdd1 (a : EP3) : EP3 :=
  @EP3.casesOn (fun _ => EP3) a fun ap an ar => ⟨Nat.add ap 1, an, Nat.add ar 1⟩
private def epEncR (r : FQ.R) : EP3 :=
  @FQ.R.casesOn (fun _ => EP3) r
    (fun a b => epSub (epEncE a) (epEncE b))
    (fun a b => epAdd1 (epSub (epEncE a) (epEncE b)))
    (fun a b => epSub (epEncE b) (epEncE a))
    (fun a b => epAdd1 (epSub (epEncE b) (epEncE a)))
    (fun a b => epSub (epEncE a) (epEncE b))
private def epGetR (rs : List FQ.R) : Nat -> FQ.R :=
  @List.rec FQ.R (fun _ => Nat -> FQ.R) (fun _ => .le (.k 0) (.k 0))
    (fun r _ ih i => @Nat.casesOn (fun _ => FQ.R) i r (fun j => ih j)) rs
private def epLim : Nat := Nat.sub (Nat.shiftLeft 1 48) 1
private def epPeel1W (p n cp cn col : Nat) : Nat :=
  let sh := Nat.mul col 48
  Nat.div
    (epDiff (Nat.land (Nat.shiftRight p sh) epLim) (Nat.land (Nat.shiftRight n sh) epLim))
    (epDiff (Nat.land (Nat.shiftRight cp sh) epLim) (Nat.land (Nat.shiftRight cn sh) epLim))
private def epPeel2W (p n p1 n1 p2 n2 c1 c2 : Nat) : Nat × Nat :=
  let s1 := Nat.mul c1 48
  let s2 := Nat.mul c2 48
  let p11 := Nat.land (Nat.shiftRight p1 s1) epLim
  let n11 := Nat.land (Nat.shiftRight n1 s1) epLim
  let p12 := Nat.land (Nat.shiftRight p2 s1) epLim
  let n12 := Nat.land (Nat.shiftRight n2 s1) epLim
  let p21 := Nat.land (Nat.shiftRight p1 s2) epLim
  let n21 := Nat.land (Nat.shiftRight n1 s2) epLim
  let p22 := Nat.land (Nat.shiftRight p2 s2) epLim
  let n22 := Nat.land (Nat.shiftRight n2 s2) epLim
  let bp1 := Nat.land (Nat.shiftRight n s1) epLim
  let bn1 := Nat.land (Nat.shiftRight p s1) epLim
  let bp2 := Nat.land (Nat.shiftRight n s2) epLim
  let bn2 := Nat.land (Nat.shiftRight p s2) epLim
  let dP := Nat.add (Nat.add (Nat.mul p11 p22) (Nat.mul n11 n22))
                    (Nat.add (Nat.mul p12 n21) (Nat.mul n12 p21))
  let dN := Nat.add (Nat.add (Nat.mul p11 n22) (Nat.mul n11 p22))
                    (Nat.add (Nat.mul p12 p21) (Nat.mul n12 n21))
  let det := epDiff dP dN
  let u1P := Nat.add (Nat.add (Nat.mul bp1 p22) (Nat.mul bn1 n22))
                     (Nat.add (Nat.mul p12 bn2) (Nat.mul n12 bp2))
  let u1N := Nat.add (Nat.add (Nat.mul bp1 n22) (Nat.mul bn1 p22))
                     (Nat.add (Nat.mul p12 bp2) (Nat.mul n12 bn2))
  let u2P := Nat.add (Nat.add (Nat.mul p11 bp2) (Nat.mul n11 bn2))
                     (Nat.add (Nat.mul bp1 n21) (Nat.mul bn1 p21))
  let u2N := Nat.add (Nat.add (Nat.mul p11 bn2) (Nat.mul n11 bp2))
                     (Nat.add (Nat.mul bp1 p21) (Nat.mul bn1 n21))
  (Nat.div (epDiff u1P u1N) det, Nat.div (epDiff u2P u2N) det)
private def epOkAcc (p n r : Nat) : Bool :=
  Nat.ble (Nat.add n 1) p && Nat.ble (Nat.add r p) (Nat.add n epLim)
private def epRunPeels (rs : List FQ.R) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool :=
  @Nat.rec (fun _ => Nat -> Nat -> Nat -> Nat -> Bool)
    (fun p n r _ => epOkAcc p n r)
    (fun _ ih p n r u =>
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
        (epForce (Nat.land (Nat.shiftRight u 1) 31) fun i1 =>
         epForce (Nat.land (Nat.shiftRight u 6) 31) fun i2 =>
         epForce (Nat.land (Nat.shiftRight u 11) 31) fun c1 =>
         epForce (Nat.land (Nat.shiftRight u 16) 31) fun c2 =>
         epForce (Nat.shiftRight u 21) fun u' =>
         epRowK (epGetR rs i1) fun row1 =>
         epRowK (epGetR rs i2) fun row2 =>
         @EP3.casesOn (fun _ => Bool) (epEncR row1) fun p1 n1 r1 =>
         @EP3.casesOn (fun _ => Bool) (epEncR row2) fun p2 n2 r2 =>
         let ww := epPeel2W p n p1 n1 p2 n2 c1 c2
         epForce ww.1 fun w1 =>
         epForce ww.2 fun w2 =>
         epForce (Nat.add (Nat.add p (Nat.mul w1 p1)) (Nat.mul w2 p2)) fun p' =>
         epForce (Nat.add (Nat.add n (Nat.mul w1 n1)) (Nat.mul w2 n2)) fun n' =>
         epForce (Nat.add (Nat.add r (Nat.mul w1 r1)) (Nat.mul w2 r2)) fun r' =>
         ih p' n' r' u')
        (epForce (Nat.land (Nat.shiftRight u 1) 31) fun idx =>
         epForce (Nat.land (Nat.shiftRight u 6) 31) fun col =>
         epForce (Nat.shiftRight u 11) fun u' =>
         epRowK (epGetR rs idx) fun row =>
         @EP3.casesOn (fun _ => Bool) (epEncR row) fun cp cn cr =>
         epForce (epPeel1W p n cp cn col) fun w =>
         epForce (Nat.add p (Nat.mul w cp)) fun p' =>
         epForce (Nat.add n (Nat.mul w cn)) fun n' =>
         epForce (Nat.add r (Nat.mul w cr)) fun r' =>
         ih p' n' r' u'))
private def epRunSeeds (rs : List FQ.R) (np : Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool :=
  @Nat.rec (fun _ => Nat -> Nat -> Nat -> Nat -> Bool)
    (fun p n r u => epRunPeels rs np p n r u)
    (fun _ ih p n r u =>
      epForce (Nat.land u 31) fun idx =>
      epForce (Nat.shiftRight u 5) fun u1 =>
      epRowK (epGetR rs idx) fun row =>
      @EP3.casesOn (fun _ => Bool) (epEncR row) fun cp cn cr =>
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u1 1) 1)
        (epForce (Nat.land (Nat.shiftRight u1 1) 63) fun wb =>
         epForce (Nat.shiftRight u1 7) fun u2 =>
         epForce (Nat.add (Nat.land u2 (Nat.sub (Nat.shiftLeft 1 wb) 1)) 1) fun w =>
         epForce (Nat.add p (Nat.mul w cp)) fun p' =>
         epForce (Nat.add n (Nat.mul w cn)) fun n' =>
         epForce (Nat.add r (Nat.mul w cr)) fun r' =>
         epForce (Nat.shiftRight u2 wb) fun u' =>
         ih p' n' r' u')
        (epForce (Nat.add p cp) fun p' =>
         epForce (Nat.add n cn) fun n' =>
         epForce (Nat.add r cr) fun r' =>
         epForce (Nat.shiftRight u1 1) fun u' =>
         ih p' n' r' u'))
private def epCheckOne (arr : V256 FQ.R) (u : Nat) : Bool :=
  let rs := epDecRows arr u
  let pcode := epPcode u
  epForce (Nat.land pcode 7) fun ns =>
  epForce (Nat.land (Nat.shiftRight pcode 3) 31) fun np =>
  epForce (Nat.shiftRight pcode 8) fun u0 =>
  epRunSeeds rs np ns 0 0 0 u0
private def epCheckAux (f : V64 Nat -> Bool) : List (V64 Nat) -> Bool
  | [] => true
  | x :: xs => f x && epCheckAux f xs
private def epCheckNEL (arr : V256 FQ.R) (c0 : V64 Nat) (rest : List (V64 Nat)) : Bool :=
  v64A (epCheckOne arr) c0 && epCheckAux (v64A (epCheckOne arr)) rest
section EPSound
private def epEvalB (B : Int) : List Int -> Int
  | [] => 0
  | c :: cs => c + B * epEvalB B cs
private def epSumAbs : List Int -> Nat
  | [] => 0
  | c :: cs => c.natAbs + epSumAbs cs
private def epDotZV (env : List Int) : Nat -> List Int -> Int
  | _, [] => 0
  | i, c :: cs => c * FQ.get env i + epDotZV env (i + 1) cs
private def epDotZ (env : List Int) : List Int -> Int
  | [] => 0
  | c :: cs => c + epDotZV env 0 cs
private def epAddL : List Int -> List Int -> List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: epAddL xs ys
private def epScaleL (k : Int) : List Int -> List Int
  | [] => []
  | x :: xs => (k * x) :: epScaleL k xs
private def epUnitL : Nat -> List Int
  | 0 => [1]
  | n + 1 => 0 :: epUnitL n
private theorem epForce_eq (x : Nat) (f : Nat -> Bool) : epForce x f = f x := by
  cases x <;> rfl
private theorem epRowK_eq (r : FQ.R) (f : FQ.R -> Bool) : epRowK r f = f r := by
  cases r <;> rfl
private theorem epEvalB_addL (B : Int) : ∀ xs ys, epEvalB B (epAddL xs ys) = epEvalB B xs + epEvalB B ys
  | [], ys => by simp [epAddL, epEvalB]
  | x :: xs, [] => by simp [epAddL, epEvalB]
  | x :: xs, y :: ys => by simp [epAddL, epEvalB, epEvalB_addL B xs ys]; ring
private theorem epEvalB_scaleL (B k : Int) : ∀ xs, epEvalB B (epScaleL k xs) = k * epEvalB B xs
  | [] => by simp [epScaleL, epEvalB]
  | x :: xs => by simp [epScaleL, epEvalB, epEvalB_scaleL B k xs]; ring
private theorem epSumAbs_addL : ∀ xs ys, epSumAbs (epAddL xs ys) <= epSumAbs xs + epSumAbs ys
  | [], ys => by simp [epAddL, epSumAbs]
  | x :: xs, [] => by simp [epAddL, epSumAbs]
  | x :: xs, y :: ys => by
    simp only [epAddL, epSumAbs]
    have h1 := epSumAbs_addL xs ys
    have h2 : (x + y).natAbs <= x.natAbs + y.natAbs := Int.natAbs_add_le x y
    omega
private theorem epSumAbs_scaleL (k : Int) : ∀ xs, epSumAbs (epScaleL k xs) = k.natAbs * epSumAbs xs
  | [] => by simp [epScaleL, epSumAbs]
  | x :: xs => by
    simp only [epScaleL, epSumAbs, Int.natAbs_mul, epSumAbs_scaleL k xs]
    rw [Nat.mul_add]
private theorem epDotZV_addL (env : List Int) : ∀ i xs ys,
    epDotZV env i (epAddL xs ys) = epDotZV env i xs + epDotZV env i ys
  | _, [], ys => by simp [epAddL, epDotZV]
  | _, x :: xs, [] => by simp [epAddL, epDotZV]
  | i, x :: xs, y :: ys => by simp [epAddL, epDotZV, epDotZV_addL env (i + 1) xs ys]; ring
private theorem epDotZ_addL (env : List Int) : ∀ xs ys,
    epDotZ env (epAddL xs ys) = epDotZ env xs + epDotZ env ys
  | [], ys => by simp [epAddL, epDotZ]
  | x :: xs, [] => by simp [epAddL, epDotZ]
  | x :: xs, y :: ys => by simp [epAddL, epDotZ, epDotZV_addL]; ring
private theorem epDotZV_scaleL (env : List Int) (k : Int) : ∀ i xs,
    epDotZV env i (epScaleL k xs) = k * epDotZV env i xs
  | _, [] => by simp [epScaleL, epDotZV]
  | i, x :: xs => by simp [epScaleL, epDotZV, epDotZV_scaleL env k (i + 1) xs]; ring
private theorem epDotZ_scaleL (env : List Int) (k : Int) : ∀ xs,
    epDotZ env (epScaleL k xs) = k * epDotZ env xs
  | [] => by simp [epScaleL, epDotZ]
  | x :: xs => by simp [epScaleL, epDotZ, epDotZV_scaleL]; ring
private theorem epDotZV_unitL (env : List Int) : ∀ i k, epDotZV env i (epUnitL k) = FQ.get env (i + k)
  | i, 0 => by simp [epUnitL, epDotZV]
  | i, k + 1 => by
    simp only [epUnitL, epDotZV, zero_mul, zero_add, epDotZV_unitL env (i + 1) k]
    congr 1; omega
private theorem epEvalB_unitL (B : Int) : ∀ n, epEvalB B (epUnitL n) = B ^ n
  | 0 => by simp [epUnitL, epEvalB]
  | n + 1 => by simp [epUnitL, epEvalB, epEvalB_unitL B n, pow_succ, mul_comm]
private theorem epSumAbs_unitL : ∀ n, epSumAbs (epUnitL n) = 1
  | 0 => rfl
  | n + 1 => by simp [epUnitL, epSumAbs, epSumAbs_unitL n]
private theorem epShift1 (k : Nat) :
    ((Nat.shiftLeft 1 (Nat.mul k 48) : Nat) : Int) = ((Nat.shiftLeft 1 48 : Nat) : Int) ^ k := by
  have h1 : Nat.shiftLeft 1 (Nat.mul k 48) = 2 ^ (48 * k) := by
    change 1 <<< (Nat.mul k 48) = 2 ^ (48 * k)
    rw [Nat.shiftLeft_eq, one_mul, Nat.mul_eq, Nat.mul_comm]
  have h2 : Nat.shiftLeft 1 48 = 2 ^ 48 := by
    change 1 <<< 48 = 2 ^ 48
    rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, h2, pow_mul]; push_cast; rfl
private def EPFitsE (env : List Int) (v : Int) (a : EP3) : Prop :=
  ∃ f : List Int, epDotZ env f = v /\
    ((a.p : Int) - (a.n : Int)) = epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) f /\
    epSumAbs f <= a.r
private theorem epFitsE_add {env : List Int} {v1 v2 : Int} {a b : EP3}
    (ha : EPFitsE env v1 a) (hb : EPFitsE env v2 b) : EPFitsE env (v1 + v2) (epAdd a b) := by
  cases a with | mk ap an ar =>
  cases b with | mk bp bn br =>
  rcases ha with ⟨f, hfv, hfe, hfr⟩; rcases hb with ⟨g, hgv, hge, hgr⟩
  dsimp only at hfe hfr hge hgr
  refine ⟨epAddL f g, by rw [epDotZ_addL, hfv, hgv], ?_, ?_⟩
  . dsimp only [epAdd]; rw [epEvalB_addL, <- hfe, <- hge]; simp only [Nat.add_eq]; push_cast; ring
  . dsimp only [epAdd]; have := epSumAbs_addL f g; simp only [Nat.add_eq]; omega
private theorem epFitsE_sub {env : List Int} {v1 v2 : Int} {a b : EP3}
    (ha : EPFitsE env v1 a) (hb : EPFitsE env v2 b) : EPFitsE env (v1 - v2) (epSub a b) := by
  cases a with | mk ap an ar =>
  cases b with | mk bp bn br =>
  rcases ha with ⟨f, hfv, hfe, hfr⟩; rcases hb with ⟨g, hgv, hge, hgr⟩
  dsimp only at hfe hfr hge hgr
  refine ⟨epAddL f (epScaleL (-1) g), by rw [epDotZ_addL, epDotZ_scaleL, hfv, hgv]; ring, ?_, ?_⟩
  . dsimp only [epSub]; rw [epEvalB_addL, epEvalB_scaleL, <- hfe, <- hge]; simp only [Nat.add_eq]; push_cast; ring
  . dsimp only [epSub]; have h1 := epSumAbs_addL f (epScaleL (-1) g); have h2 := epSumAbs_scaleL (-1) g
    simp only [Nat.add_eq] at h1 ⊢; simp at h2; omega
private theorem epFitsE_mul {env : List Int} (c : Int) {v : Int} {a : EP3}
    (ha : EPFitsE env v a) : EPFitsE env (c * v) (epMul c a) := by
  cases a; rcases ha with ⟨f, hfv, hfe, hfr⟩
  refine ⟨epScaleL c f, by rw [epDotZ_scaleL, hfv], ?_, ?_⟩
  . rw [epEvalB_scaleL, <- hfe]; cases c with
    | ofNat k => simp only [epMul, Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; ring
    | negSucc k => simp only [epMul, Int.negSucc_eq, Nat.add_eq, Nat.mul_eq]; push_cast; ring
  . rw [epSumAbs_scaleL]; cases c with
    | ofNat k => exact Nat.mul_le_mul_left k hfr
    | negSucc k => exact Nat.mul_le_mul_left (k + 1) hfr
private theorem epEncE_fits (env : List Int) : ∀ e : FQ.E, EPFitsE env (FQ.den env e) (epEncE e)
  | .v i => by
    refine ⟨epUnitL (i + 1), ?_, ?_, by rw [epSumAbs_unitL]; exact le_refl _⟩
    . simp [epUnitL, epDotZ, epDotZV_unitL, FQ.den]
    . simp only [epEncE, Nat.cast_zero, sub_zero, epEvalB_unitL]; exact epShift1 (i + 1)
  | .k c => by
    refine ⟨[c], by simp [epDotZ, epDotZV, FQ.den], ?_, ?_⟩
    . cases c with
      | ofNat k => simp [epEncE, epEvalB]
      | negSucc k => simp [epEncE, epEvalB, Int.negSucc_eq, Nat.add_eq]
    . cases c with
      | ofNat k => simp [epEncE, epSumAbs]
      | negSucc k => simp [epEncE, epSumAbs, Nat.add_eq]
  | .add a b => epFitsE_add (epEncE_fits env a) (epEncE_fits env b)
  | .sub a b => epFitsE_sub (epEncE_fits env a) (epEncE_fits env b)
  | .mul c a => epFitsE_mul c (epEncE_fits env a)
  | .mulr a c => by
    have h := epFitsE_mul c (epEncE_fits env a)
    simpa [FQ.den, mul_comm, epEncE] using h
  | .neg a => by
    rcases epEncE_fits env a with ⟨f, hfv, hfe, hfr⟩
    have hneg : epEncE (.neg a) = ⟨(epEncE a).n, (epEncE a).p, (epEncE a).r⟩ := by
      change (@EP3.casesOn (fun _ => EP3) (epEncE a) fun ap an ar => ⟨an, ap, ar⟩) = _
      cases epEncE a; rfl
    refine ⟨epScaleL (-1) f, by rw [epDotZ_scaleL, hfv]; simp [FQ.den], ?_, ?_⟩
    . rw [hneg]; dsimp only; rw [epEvalB_scaleL, <- hfe]; ring
    . rw [hneg]; dsimp only; rw [epSumAbs_scaleL]; simpa using hfr
private def EPFitsR (env : List Int) (p n r : Nat) : Prop :=
  ∃ f : List Int, epDotZ env f <= 0 /\
    ((p : Int) - (n : Int)) = epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) f /\
    epSumAbs f <= r
private theorem epFitsR_zero (env : List Int) : EPFitsR env 0 0 0 :=
  ⟨[], by simp [epDotZ], by simp [epEvalB], by simp [epSumAbs]⟩
private theorem epFitsR_add1 {env : List Int} {v : Int} {a : EP3}
    (ha : EPFitsE env v a) (hv : v + 1 <= 0) :
    EPFitsR env (epAdd1 a).p (epAdd1 a).n (epAdd1 a).r := by
  cases a with | mk ap an ar =>
  rcases ha with ⟨f, hfv, hfe, hfr⟩
  dsimp only at hfe hfr
  refine ⟨epAddL f [1], by rw [epDotZ_addL, hfv]; simp [epDotZ, epDotZV]; omega, ?_, ?_⟩
  . dsimp only [epAdd1]; rw [epEvalB_addL, <- hfe]; simp only [epEvalB, mul_zero, add_zero, Nat.add_eq]; push_cast; ring
  . dsimp only [epAdd1]; have := epSumAbs_addL f [1]; simp only [epSumAbs, add_zero, Nat.add_eq] at this ⊢; omega
private theorem epEncR_fits {env : List Int} {r : FQ.R} (hr : FQ.rden env r) :
    EPFitsR env (epEncR r).p (epEncR r).n (epEncR r).r := by
  cases r with
  | le a b =>
    rcases epFitsE_sub (epEncE_fits env a) (epEncE_fits env b) with ⟨f, hfv, hfe, hfr⟩
    have : FQ.den env a <= FQ.den env b := hr
    exact ⟨f, by omega, hfe, hfr⟩
  | lt a b =>
    have : FQ.den env a < FQ.den env b := hr
    exact epFitsR_add1 (epFitsE_sub (epEncE_fits env a) (epEncE_fits env b)) (by omega)
  | ge a b =>
    rcases epFitsE_sub (epEncE_fits env b) (epEncE_fits env a) with ⟨f, hfv, hfe, hfr⟩
    have : FQ.den env a >= FQ.den env b := hr
    exact ⟨f, by omega, hfe, hfr⟩
  | gt a b =>
    have : FQ.den env a > FQ.den env b := hr
    exact epFitsR_add1 (epFitsE_sub (epEncE_fits env b) (epEncE_fits env a)) (by omega)
  | eq a b =>
    rcases epFitsE_sub (epEncE_fits env a) (epEncE_fits env b) with ⟨f, hfv, hfe, hfr⟩
    have : FQ.den env a = FQ.den env b := hr
    exact ⟨f, by omega, hfe, hfr⟩
private theorem epFitsR_step {env : List Int} {p n r cp cn cr : Nat}
    (w : Nat) (ha : EPFitsR env p n r) (hc : EPFitsR env cp cn cr) :
    EPFitsR env (Nat.add p (Nat.mul w cp)) (Nat.add n (Nat.mul w cn)) (Nat.add r (Nat.mul w cr)) := by
  rcases ha with ⟨f, hf, hfe, hfr⟩; rcases hc with ⟨g, hg, hge, hgr⟩
  refine ⟨epAddL f (epScaleL (w : Int) g), ?_, ?_, ?_⟩
  . rw [epDotZ_addL, epDotZ_scaleL]
    have : (w : Int) * epDotZ env g <= 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) hg
    omega
  . rw [epEvalB_addL, epEvalB_scaleL, <- hfe, <- hge]; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
  . have h1 := epSumAbs_addL f (epScaleL (w : Int) g)
    have h2 := epSumAbs_scaleL (w : Int) g
    rw [Int.natAbs_natCast] at h2
    have h3 : w * epSumAbs g <= w * cr := Nat.mul_le_mul_left w hgr
    simp only [Nat.add_eq, Nat.mul_eq]; omega
private theorem epGetR_holds {env : List Int} : ∀ (rs : List FQ.R) (i : Nat),
    FQ.All env rs -> FQ.rden env (epGetR rs i)
  | [], _, _ => le_refl 0
  | r :: rs, 0, ⟨hr, _⟩ => hr
  | _ :: rs, i + 1, ⟨_, hrs⟩ => epGetR_holds rs i hrs
private theorem epEvalB_eq_zero {B : Int} (hB : 0 < B) : ∀ (cs : List Int),
    (epSumAbs cs : Int) < B -> epEvalB B cs = 0 -> ∀ c ∈ cs, c = 0
  | [], _, _, _, hm => nomatch hm
  | c :: rest, hsum, heq, x, hx => by
    simp only [epSumAbs, epEvalB, Nat.cast_add] at hsum heq
    have hr0 : epEvalB B rest = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . have hle : epEvalB B rest <= -1 := by omega
        have hm1 : B * epEvalB B rest <= -B := by nlinarith
        have hc : c <= (c.natAbs : Int) := Int.le_natAbs; omega
      . have hge : 1 <= epEvalB B rest := by omega
        have hm1 : B <= B * epEvalB B rest := by nlinarith
        have hc : -(c.natAbs : Int) <= c := by omega
        omega
    have hc0 : c = 0 := by rw [hr0, mul_zero, add_zero] at heq; exact heq
    rcases List.mem_cons.mp hx with rfl | hmem
    . exact hc0
    . exact epEvalB_eq_zero hB rest (by omega) hr0 x hmem
private theorem epDotZV_zero (env : List Int) : ∀ i cs, (∀ c ∈ cs, c = 0) -> epDotZV env i cs = 0
  | _, [], _ => rfl
  | i, c :: cs, h => by
    have hc0 : c = 0 := h c (List.mem_cons_self ..)
    rw [epDotZV, hc0, zero_mul, zero_add, epDotZV_zero env (i + 1) cs (fun x hx => h x (List.mem_cons_of_mem c hx))]
private theorem epOkAcc_false {env : List Int} {p n r : Nat}
    (ha : EPFitsR env p n r) (hok : epOkAcc p n r = true) : False := by
  unfold epOkAcc epLim at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hok
  have hB_eq : (Nat.shiftLeft 1 48 : Nat) = 2 ^ 48 := by
    change 1 <<< 48 = 2 ^ 48
    rw [Nat.shiftLeft_eq, one_mul]
  have hB_pos : (0 : Int) < ((Nat.shiftLeft 1 48 : Nat) : Int) := by rw [hB_eq]; positivity
  have hlim_eq : ((Nat.sub (Nat.shiftLeft 1 48) 1 : Nat) : Int) = ((Nat.shiftLeft 1 48 : Nat) : Int) - 1 := by
    have h1 : 1 <= Nat.shiftLeft 1 48 := by rw [hB_eq]; exact Nat.one_le_two_pow
    change (((Nat.shiftLeft 1 48) - 1 : Nat) : Int) = _; rw [Nat.cast_sub h1]; simp
  rcases ha with ⟨f, hfle, hfe, hfr⟩
  cases f with
  | nil => simp [epEvalB] at hfe; omega
  | cons c0 rest =>
    simp only [epEvalB, epSumAbs, epDotZ] at hfle hfe hfr
    have hr0 : epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) rest = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . have hle : epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) rest <= -1 := by omega
        have hm1 : ((Nat.shiftLeft 1 48 : Nat) : Int) * epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) rest <= -((Nat.shiftLeft 1 48 : Nat) : Int) := by nlinarith
        have hc : c0 <= (c0.natAbs : Int) := Int.le_natAbs; omega
      . have hge : 1 <= epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) rest := by omega
        have hm1 : ((Nat.shiftLeft 1 48 : Nat) : Int) <= ((Nat.shiftLeft 1 48 : Nat) : Int) * epEvalB ((Nat.shiftLeft 1 48 : Nat) : Int) rest := by nlinarith
        have hc : -(c0.natAbs : Int) <= c0 := by omega
        omega
    have hall0 := epEvalB_eq_zero hB_pos rest (by omega) hr0
    have hdz0 := epDotZV_zero env 0 rest hall0
    rw [hr0, mul_zero, add_zero] at hfe; rw [hdz0, add_zero] at hfle; omega
private theorem epRunPeels_succ (rs : List FQ.R) (k p n r u : Nat) :
    epRunPeels rs (k + 1) p n r u =
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
        (epForce (Nat.land (Nat.shiftRight u 1) 31) fun i1 =>
         epForce (Nat.land (Nat.shiftRight u 6) 31) fun i2 =>
         epForce (Nat.land (Nat.shiftRight u 11) 31) fun c1 =>
         epForce (Nat.land (Nat.shiftRight u 16) 31) fun c2 =>
         epForce (Nat.shiftRight u 21) fun u' =>
         epRowK (epGetR rs i1) fun row1 =>
         epRowK (epGetR rs i2) fun row2 =>
         @EP3.casesOn (fun _ => Bool) (epEncR row1) fun p1 n1 r1 =>
         @EP3.casesOn (fun _ => Bool) (epEncR row2) fun p2 n2 r2 =>
         let ww := epPeel2W p n p1 n1 p2 n2 c1 c2
         epForce ww.1 fun w1 =>
         epForce ww.2 fun w2 =>
         epForce (Nat.add (Nat.add p (Nat.mul w1 p1)) (Nat.mul w2 p2)) fun p' =>
         epForce (Nat.add (Nat.add n (Nat.mul w1 n1)) (Nat.mul w2 n2)) fun n' =>
         epForce (Nat.add (Nat.add r (Nat.mul w1 r1)) (Nat.mul w2 r2)) fun r' =>
         epRunPeels rs k p' n' r' u')
        (epForce (Nat.land (Nat.shiftRight u 1) 31) fun idx =>
         epForce (Nat.land (Nat.shiftRight u 6) 31) fun col =>
         epForce (Nat.shiftRight u 11) fun u' =>
         epRowK (epGetR rs idx) fun row =>
         @EP3.casesOn (fun _ => Bool) (epEncR row) fun cp cn cr =>
         epForce (epPeel1W p n cp cn col) fun w =>
         epForce (Nat.add p (Nat.mul w cp)) fun p' =>
         epForce (Nat.add n (Nat.mul w cn)) fun n' =>
         epForce (Nat.add r (Nat.mul w cr)) fun r' =>
         epRunPeels rs k p' n' r' u') := rfl
private theorem epRunPeels_false {env : List Int} {rs : List FQ.R} (hrs : FQ.All env rs) :
    ∀ (k p n r u : Nat), EPFitsR env p n r -> epRunPeels rs k p n r u = true -> False
  | 0, p, n, r, _, ha, hok => epOkAcc_false ha hok
  | k + 1, p, n, r, u, ha, hok => by
    rw [epRunPeels_succ] at hok
    simp only [epForce_eq, epRowK_eq] at hok
    cases ht : Nat.beq (Nat.land u 1) 0 with
    | true =>
      rw [ht] at hok; dsimp only at hok
      have hc := epEncR_fits (epGetR_holds rs (Nat.land (Nat.shiftRight u 1) 31) hrs)
      cases hq : epEncR (epGetR rs (Nat.land (Nat.shiftRight u 1) 31)) with | mk cp cn cr =>
      simp only [hq] at hok hc
      exact epRunPeels_false hrs k _ _ _ _ (epFitsR_step _ ha hc) hok
    | false =>
      rw [ht] at hok; dsimp only at hok
      have hc1 := epEncR_fits (epGetR_holds rs (Nat.land (Nat.shiftRight u 1) 31) hrs)
      have hc2 := epEncR_fits (epGetR_holds rs (Nat.land (Nat.shiftRight u 6) 31) hrs)
      cases hq1 : epEncR (epGetR rs (Nat.land (Nat.shiftRight u 1) 31)) with | mk p1 n1 r1 =>
      cases hq2 : epEncR (epGetR rs (Nat.land (Nat.shiftRight u 6) 31)) with | mk p2 n2 r2 =>
      simp only [hq1, hq2] at hok hc1 hc2
      exact epRunPeels_false hrs k _ _ _ _ (epFitsR_step _ (epFitsR_step _ ha hc1) hc2) hok
private theorem epRunSeeds_succ (rs : List FQ.R) (np k p n r u : Nat) :
    epRunSeeds rs np (k + 1) p n r u =
      (epForce (Nat.land u 31) fun idx =>
       epForce (Nat.shiftRight u 5) fun u1 =>
       epRowK (epGetR rs idx) fun row =>
       @EP3.casesOn (fun _ => Bool) (epEncR row) fun cp cn cr =>
       @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u1 1) 1)
         (epForce (Nat.land (Nat.shiftRight u1 1) 63) fun wb =>
          epForce (Nat.shiftRight u1 7) fun u2 =>
          epForce (Nat.add (Nat.land u2 (Nat.sub (Nat.shiftLeft 1 wb) 1)) 1) fun w =>
          epForce (Nat.add p (Nat.mul w cp)) fun p' =>
          epForce (Nat.add n (Nat.mul w cn)) fun n' =>
          epForce (Nat.add r (Nat.mul w cr)) fun r' =>
          epForce (Nat.shiftRight u2 wb) fun u' =>
          epRunSeeds rs np k p' n' r' u')
         (epForce (Nat.add p cp) fun p' =>
          epForce (Nat.add n cn) fun n' =>
          epForce (Nat.add r cr) fun r' =>
          epForce (Nat.shiftRight u1 1) fun u' =>
          epRunSeeds rs np k p' n' r' u')) := rfl
private theorem epRunSeeds_false {env : List Int} {rs : List FQ.R} {np : Nat} (hrs : FQ.All env rs) :
    ∀ (k p n r u : Nat), EPFitsR env p n r -> epRunSeeds rs np k p n r u = true -> False
  | 0, p, n, r, u, ha, hok => epRunPeels_false hrs np p n r u ha hok
  | k + 1, p, n, r, u, ha, hok => by
    rw [epRunSeeds_succ] at hok
    simp only [epForce_eq, epRowK_eq] at hok
    have hc := epEncR_fits (epGetR_holds rs (Nat.land u 31) hrs)
    cases hq : epEncR (epGetR rs (Nat.land u 31)) with | mk cp cn cr =>
    simp only [hq] at hok hc
    cases ht : Nat.beq (Nat.land (Nat.shiftRight u 5) 1) 1 with
    | true =>
      rw [ht] at hok; dsimp only at hok
      have h1 := epFitsR_step 1 ha hc
      simp only [Nat.mul_eq, one_mul] at h1
      exact epRunSeeds_false hrs k _ _ _ _ h1 hok
    | false =>
      rw [ht] at hok; dsimp only at hok
      exact epRunSeeds_false hrs k _ _ _ _ (epFitsR_step _ ha hc) hok
private theorem epCheckOne_false {env : List Int} {arr : V256 FQ.R} {u : Nat}
    (hok : epCheckOne arr u = true) (hrs : FQ.All env (epDecRows arr u)) : False := by
  unfold epCheckOne at hok; simp only [epForce_eq] at hok
  exact epRunSeeds_false hrs _ 0 0 0 _ (epFitsR_zero env) hok
private theorem v4A_g {α : Type} {f : α -> Bool} {v : V4 α}
    (h : v4A f v = true) (k : Nat) : f (v4G v k) = true := by
  simp only [v4A, Bool.and_eq_true] at h
  rcases k with _ | _ | _ | _ | _
  . exact h.1.1.1
  . exact h.1.1.2
  . exact h.1.2
  . exact h.2
  . exact h.2
private theorem v64A_g {α : Type} {f : α -> Bool} {v : V64 α}
    (h : v64A f v = true) (k : Nat) : f (v64G v k) = true :=
  v4A_g (v4A_g (v4A_g h _) _) _
private theorem epCheckAux_g {f : V64 Nat -> Bool} {c0 : V64 Nat} (h0 : f c0 = true) :
    ∀ (xs : List (V64 Nat)) (k : Nat), epCheckAux f xs = true -> f (epNELGAux c0 xs k) = true
  | [], _, _ => h0
  | x :: xs, 0, h => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: xs, k + 1, h => epCheckAux_g h0 xs k ((Bool.and_eq_true _ _ |>.mp h).2)
private theorem epCheckNEL_g (arr : V256 FQ.R) (c0 : V64 Nat) (rest : List (V64 Nat))
    (h : epCheckNEL arr c0 rest = true) (i : Nat) :
    epCheckOne arr (epGetC c0 rest i) = true := by
  have ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
  apply v64A_g
  cases Nat.shiftRight i 6 with
  | zero => exact h0
  | succ j => exact epCheckAux_g h0 rest j hr
private theorem epRefute (env : List Int) (arr : V256 FQ.R) (c0 : V64 Nat) (rest : List (V64 Nat))
    (hok : epCheckNEL arr c0 rest = true) (i : Nat) (hrs : FQ.All env (epDecRows arr (epGetC c0 rest i))) : False :=
  epCheckOne_false (epCheckNEL_g arr c0 rest hok i) hrs
end EPSound
end EvenPeel77
private def epQArrp0 : V64 (FQ.R) := ⟨⟨⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.add (.sub (.v 8) (.v 10)) (.k 32))),(.le (.k 0) (.add (.neg (.v 8)) (.mul 64 (.v 15)))),(.le (.k 0) (.sub (.neg (.v 15)) (.k 1)))⟩,⟨(.le (.k 0) (.v 0)),(.le (.k 0) (.sub (.v 0) (.v 1))),(.le (.k 0) (.add (.v 0) (.v 3))),(.le (.k 0) (.v 4))⟩,⟨(.le (.k 0) (.sub (.add (.sub (.sub (.mul 3 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 6))),(.le (.k 0) (.add (.v 0) (.v 11))),(.le (.k 0) (.sub (.v 8) (.mul 64 (.v 15)))),(.le (.k 0) (.v 12))⟩,⟨(.le (.k 0) (.neg (.v 10))),(.le (.k 0) (.sub (.sub (.add (.v 0) (.v 4)) (.v 5)) (.v 6))),(.le (.k 0) (.neg (.v 2))),(.le (.k 0) (.v 15))⟩⟩,⟨⟨(.le (.k 0) (.neg (.v 14))),(.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 41852423 (.v 1))) (.mul 73778485 (.v 2))) (.mul 30609576 (.v 3))) (.mul 18914689 (.v 4))) (.mul 9897803 (.v 5))) (.mul 22842762 (.v 6))) (.mul 6800069 (.v 8))) (.mul 10492696 (.v 10))) (.mul 10590105 (.v 11))) (.mul 10590105 (.v 12))) (.mul 13776892 (.v 14))) (.k 0)),(.le (.k 0) (.v 2)),(.le (.k 0) (.sub (.v 4) (.v 11)))⟩,⟨(.le (.k 0) (.add (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 11))) (.k 1))),(.le (.k 0) (.sub (.v 7) (.mul 2 (.v 14)))),(.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.mul 16 (.v 13)))),(.le (.k 0) (.add (.add (.add (.sub (.sub (.v 6) (.v 7)) (.v 10)) (.v 11)) (.v 12)) (.k 1)))⟩,⟨(.le (.k 0) (.sub (.v 14) (.k 1))),(.le (.k 0) (.neg (.v 13))),(.le (.k 0) (.neg (.v 5))),(.le (.k 0) (.sub (.v 5) (.k 1)))⟩,⟨(.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 16 (.v 13)))),(.le (.k 0) (.sub (.add (.v 0) (.v 4)) (.v 6))),(.le (.k 0) (.sub (.v 13) (.k 1))),(.le (.k 0) (.sub (.v 2) (.k 1)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 2)) (.k 1))),(.le (.k 0) (.add (.neg (.v 7)) (.k 1))),(.le (.k 0) (.sub (.v 4) (.k 2))),(.le (.k 0) (.neg (.v 6)))⟩,⟨(.le (.k 0) (.add (.neg (.v 5)) (.k 1))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.mul 2 (.v 16)))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 2 (.v 17)))),(.le (.k 0) (.sub (.neg (.v 16)) (.k 1)))⟩,⟨(.le (.k 0) (.neg (.v 17))),(.le (.k 0) (.v 7)),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 2 (.v 17)))),(.le (.k 0) (.sub (.v 10) (.k 32)))⟩,⟨(.le (.k 0) (.sub (.v 17) (.k 1))),(.le (.k 0) (.add (.sub (.v 12) (.v 17)) (.k 1))),(.le (.k 0) (.add (.neg (.v 12)) (.mul 2 (.v 18)))),(.le (.k 0) (.add (.neg (.v 18)) (.k 14)))⟩⟩,⟨⟨(.le (.k 0) (.neg (.v 16))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.mul 2 (.v 16)))),(.le (.k 0) (.sub (.v 16) (.k 1))),(.le (.k 0) (.add (.neg (.v 18)) (.k 15)))⟩,⟨(.le (.k 0) (.v 5)),(.le (.k 0) (.sub (.v 12) (.mul 2 (.v 18)))),(.le (.k 0) (.sub (.v 18) (.k 15))),(.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.v 5)))⟩,⟨(.le (.k 0) (.sub (.v 18) (.k 16))),(.le (.k 0) (.neg (.v 15))),(.le (.k 0) (.add (.neg (.v 8)) (.v 10))),(.le (.k 0) (.sub (.v 15) (.k 1)))⟩,⟨(.le (.k 0) (.v 16)),(.le (.k 0) (.sub (.v 6) (.k 1))),(.le (.k 0) (.add (.neg (.v 14)) (.k 1))),(.le (.k 0) (.sub (.v 14) (.k 2)))⟩⟩⟩
private def epQArrp1 : V64 (FQ.R) := ⟨⟨⟨(.le (.k 0) (.sub (.v 7) (.k 1))),(.le (.k 0) (.sub (.v 4) (.k 1))),(.le (.k 0) (.sub (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 10)))),(.le (.k 0) (.add (.neg (.v 13)) (.k 2)))⟩,⟨(.le (.k 0) (.add (.neg (.v 17)) (.k 13))),(.le (.k 0) (.sub (.v 17) (.k 14))),(.le (.k 0) (.add (.neg (.v 17)) (.k 12))),(.le (.k 0) (.add (.neg (.v 17)) (.k 11)))⟩,⟨(.le (.k 0) (.add (.neg (.v 16)) (.k 1))),(.le (.k 0) (.sub (.v 16) (.k 2))),(.le (.k 0) (.sub (.v 17) (.k 12))),(.le (.k 0) (.add (.neg (.v 18)) (.k 5)))⟩,⟨(.le (.k 0) (.sub (.v 18) (.k 6))),(.le (.k 0) (.v 1)),(.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.k 1))),(.le (.k 0) (.sub (.add (.sub (.neg (.v 0)) (.v 4)) (.v 6)) (.k 1)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 13)) (.k 1))),(.le (.k 0) (.sub (.v 17) (.k 13))),(.le (.k 0) (.add (.neg (.v 6)) (.k 38))),(.le (.k 0) (.sub (.v 13) (.k 2)))⟩,⟨(.le (.k 0) (.add (.add (.neg (.v 7)) (.mul 2 (.v 14))) (.k 1))),(.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 10)))),(.le (.k 0) (.sub (.v 6) (.k 39))),(.le (.k 0) (.add (.neg (.v 6)) (.k 39)))⟩,⟨(.le (.k 0) (.sub (.v 6) (.k 40))),(.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.v 6))),(.le (.k 0) (.sub (.v 13) (.k 3))),(.le (.k 0) (.add (.neg (.v 17)) (.k 10)))⟩,⟨(.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 5 (.v 0)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 6))) (.mul 4 (.v 10))) (.k 2))),(.le (.k 0) (.add (.neg (.v 18)) (.k 4))),(.le (.k 0) (.sub (.v 18) (.k 5))),(.le (.k 0) (.sub (.v 17) (.k 11)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 17)) (.k 31))),(.le (.k 0) (.sub (.v 17) (.k 32))),(.le (.k 0) (.add (.neg (.v 13)) (.k 8))),(.le (.k 0) (.sub (.v 13) (.k 9)))⟩,⟨(.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 5)) (.k 1))),(.lt (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 54475607 (.v 1))) (.mul 88502303 (.v 2))) (.mul 32246323 (.v 3))) (.mul 18460210 (.v 4))) (.mul 6443582 (.v 5))) (.mul 19576194 (.v 6))) (.mul 6786479 (.v 8))) (.mul 18236899 (.v 10))) (.mul 18306049 (.v 11))) (.mul 18306049 (.v 12))) (.mul 24351248 (.v 14))) (.k 0)),(.le (.k 0) (.neg (.v 18))),(.le (.k 0) (.neg (.v 0)))⟩,⟨(.le (.k 0) (.sub (.v 0) (.k 1))),(.le (.k 0) (.sub (.v 18) (.k 1))),(.le (.k 0) (.sub (.neg (.v 13)) (.k 1))),(.le (.k 0) (.add (.neg (.v 6)) (.k 1)))⟩,⟨(.le (.k 0) (.v 13)),(.le (.k 0) (.sub (.v 6) (.k 2))),(.le (.k 0) (.add (.neg (.v 17)) (.k 1))),(.le (.k 0) (.sub (.v 17) (.k 2)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 18)) (.k 13))),(.le (.k 0) (.add (.neg (.v 18)) (.k 12))),(.le (.k 0) (.sub (.v 18) (.k 13))),(.le (.k 0) (.sub (.v 18) (.k 14)))⟩,⟨(.le (.k 0) (.add (.neg (.v 10)) (.mul 32 (.v 20)))),(.le (.k 0) (.add (.neg (.v 20)) (.k 2))),(.le (.k 0) (.sub (.v 10) (.mul 32 (.v 20)))),(.le (.k 0) (.sub (.v 20) (.k 3)))⟩,⟨(.le (.k 0) (.add (.neg (.v 13)) (.k 7))),(.le (.k 0) (.add (.neg (.v 17)) (.k 32))),(.le (.k 0) (.sub (.v 13) (.k 8))),(.le (.k 0) (.add (.neg (.v 15)) (.k 1)))⟩,⟨(.le (.k 0) (.sub (.v 17) (.k 33))),(.le (.k 0) (.sub (.v 15) (.k 2))),(.le (.k 0) (.sub (.add (.add (.mul 6 (.v 0)) (.mul 4 (.v 3))) (.v 4)) (.mul 2 (.v 6)))),(.le (.k 0) (.neg (.v 9)))⟩⟩⟩
private def epQArrp2 : V64 (FQ.R) := ⟨⟨⟨(.lt (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.mul 100000000 (.v 0)) (.mul 56564734 (.v 1))) (.mul 100000000 (.v 2))) (.mul 44693814 (.v 3))) (.mul 26816288 (.v 4))) (.mul 24520084 (.v 5))) (.mul 34081441 (.v 6))) (.mul 7161387 (.v 8))) (.mul 1245188 (.v 9))) (.mul 10197310 (.v 10))) (.mul 10404842 (.v 11))) (.mul 10404842 (.v 12))) (.mul 20809684 (.v 14))) (.k 0)),(.le (.k 0) (.add (.sub (.mul 2 (.v 0)) (.mul 2 (.v 6))) (.v 7))),(.le (.k 0) (.add (.neg (.v 14)) (.k 2))),(.le (.k 0) (.sub (.v 14) (.k 3)))⟩,⟨(.le (.k 0) (.sub (.v 5) (.v 9))),(.le (.k 0) (.add (.neg (.v 6)) (.k 2))),(.le (.k 0) (.sub (.v 6) (.k 3))),(.le (.k 0) (.add (.neg (.v 18)) (.k 16)))⟩,⟨(.le (.k 0) (.add (.neg (.v 14)) (.k 3))),(.le (.k 0) (.sub (.v 14) (.k 4))),(.le (.k 0) (.sub (.v 18) (.k 17))),(.le (.k 0) (.add (.neg (.v 17)) (.k 30)))⟩,⟨(.le (.k 0) (.add (.neg (.v 17)) (.k 29))),(.le (.k 0) (.sub (.v 17) (.k 30))),(.le (.k 0) (.sub (.v 17) (.k 31))),(.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 48680213 (.v 1))) (.mul 51524029 (.v 2))) (.mul 28583737 (.v 3))) (.mul 16544327 (.v 4))) (.mul 5464633 (.v 5))) (.mul 20516770 (.v 6))) (.mul 6511679 (.v 8))) (.mul 10506138 (.v 10))) (.mul 10572848 (.v 11))) (.mul 10572848 (.v 12))) (.mul 11700076 (.v 14))) (.k 0))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 16)) (.k 2))),(.le (.k 0) (.sub (.v 16) (.k 3))),(.le (.k 0) (.add (.neg (.v 17)) (.k 9))),(.le (.k 0) (.sub (.v 17) (.k 10)))⟩,⟨(.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 49922026 (.v 1))) (.mul 65455925 (.v 2))) (.mul 30137944 (.v 3))) (.mul 17252157 (.v 4))) (.mul 8740360 (.v 5))) (.mul 22102794 (.v 6))) (.mul 6493428 (.v 8))) (.mul 9592586 (.v 10))) (.mul 9649489 (.v 11))) (.mul 9649489 (.v 12))) (.mul 11859514 (.v 14))) (.k 0)),(.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.k 4))),(.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 51768206 (.v 1))) (.mul 64728014 (.v 2))) (.mul 29585629 (.v 3))) (.mul 17102110 (.v 4))) (.mul 7497531 (.v 5))) (.mul 21547848 (.v 6))) (.mul 6517487 (.v 8))) (.mul 10079672 (.v 10))) (.mul 10099577 (.v 11))) (.mul 10099577 (.v 12))) (.mul 10653042 (.v 14))) (.k 0)),(.le (.k 0) (.sub (.neg (.v 14)) (.k 1)))⟩,⟨(.le (.k 0) (.add (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 19)))),(.le (.k 0) (.neg (.v 19))),(.le (.k 0) (.sub (.sub (.v 7) (.v 12)) (.mul 2 (.v 14)))),(.le (.k 0) (.v 14))⟩,⟨(.lt (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 67076932 (.v 1))) (.mul 65015083 (.v 2))) (.mul 27532732 (.v 3))) (.mul 16636448 (.v 4))) (.mul 5830820 (.v 5))) (.mul 22467268 (.v 6))) (.mul 7146023 (.v 8))) (.mul 100000000 (.v 9))) (.mul 8536639 (.v 10))) (.mul 38338361 (.v 12))) (.mul 23323278 (.v 14))) (.k 0)),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 4 (.v 18)))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 4 (.v 18)))),(.le (.k 0) (.sub (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 19))))⟩⟩,⟨⟨(.le (.k 0) (.sub (.v 19) (.k 1))),(.le (.k 0) (.sub (.neg (.v 19)) (.k 1))),(.le (.k 0) (.v 19)),(.le (.k 0) (.v 6))⟩,⟨(.le (.k 0) (.sub (.add (.v 3) (.v 6)) (.k 1))),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩,⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩,⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩⟩,⟨⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩,⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩,⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩,⟨(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10)),(.le (.k 0) (.v 10))⟩⟩⟩
private def epQArr : V256 (FQ.R) := ⟨epQArrp0,epQArrp1,epQArrp2,epQArrp0⟩
private def epQCp0 : V64 Nat := ⟨⟨⟨0x581019224232060402004,_h0,_h1,_h2⟩,⟨0x200821b0711ce14c60c821e541a49cd4169196bea5cb44c94e4223c1e1c1a3a181614382a2826100a090,0x6140121c3e2,_h3,0xc1448609228a34052504e4c4a480e6⟩,⟨0x24f1848b4c48aa0c240c1284039c39104bce5b0931ab60f22258324e562e544a2c2a0228105248240b1,0x10245c304c40a90486ac7616a3cc494e78870801b587f5170b06f4223c4e1c3a5a2e4c4a382a02281052480b1,_h4,_h5⟩,⟨_h6,_h7,_h8,_h9⟩⟩,⟨⟨_ha,_hb,_hc,_hd⟩,⟨_he,_hf,(_x0 _ha 31 0xf0060040000000e00027002004b5166000000009c0cc8f0040c50541c6cb),0x40104368e339c29cc416a356424f30c224ae1ee6961208fd813e50d98d6223c1c3a5a562e4c382a022810480a090⟩,⟨_hg,0x21a080c20a83543acb49e624a308e70870821b104ffea2e2b86e4223c42403a5a2e4c382a022810480a090,_hh,0x45c304c40230d493c5484039a390e2a085b0f3125356a1a0f2228a4e86845a6e544a2c2a02281210480b1⟩,⟨(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 117 0x7461),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 122 0x63),(_x0 _h4 79 0x310200803137bbc90b60376cb56b864ee5bb2e57966738d72ba0503ec01e5b16c18f0205),0x908d0a63403296945a5c4⟩⟩,⟨⟨_hi,0x392394138610885988420811c476a0849e562c10529c249aa,_hj,0x807b88220f24e58c780aa39621526988458318308294502ac7220a27886aa6e5404622ca80210249b1⟩,⟨0xe50e60501842220b24e59484a0811c4967686849e142c7410529c249ac,0x180f290218c0911398342726034306e4a2a28248,_hk,0x1ca1ca09c308432cc420f4a08124486a030849e562c2a109c249ab⟩,⟨_hl,0xc1458619269a90c00a0f710441e49cb18f015472c42842631222b0727ca27886aa5a6e04622ca8021048252,0x728730280c210d061272c8424f5a0812c4a6763086849e142c2a74109c249ad,0x811e1402242302a3⟩,⟨0xc47b88396a1d873444041206c2a49186498d5a629fd110874e00d4227e86845a564c2c2a02281048240a090,_hm,0x6086f050838929621cac5d0a3c69c0d3a4930c100e688441230222ba1c72b4b8b2845a6e5c4c04382a02680b2,_hn⟩⟩,⟨⟨_ho,_hp,0x41c4a46122f310090829660c2395acc9479cd5840106a1a0f2224e76b2845a4c144a2a0228121048240b1,0x41a49cb28c220608072b151acf324e3106a4208844631ee222c076b8b2845a4c142a021052480a090⟩,⟨0x6186245c621278aa040104e80e43928296c3cc834949ab41230222c4c27876845a5414622c2a281068240a092,(_x0 _hk 62 0x310201e8c13da986dac185879ee62f2533807fbd2c50bd8d22800018028b68f8db783060005),0x6006122342324ec84a124,0x4028835041396390a4c1849c61a2e30c6a0b49ed411ee2ca78201e321c181614622c10680e0a090⟩,⟨0x588f610349e6181822e1883a4d426d416494408400d4be0037b23e304cace5060cc301e1c1a2e5c4c144a2a000c0b2,0x1061264a00c46522f30a29c301623da40d371a81d272c420416522cad05060cc301e32c82e5c4c144a2c2a0010253,0x6b0427b88298449e2a0201cc1c861cc241a49cd496a4120f2ca58301e321c181654142c2a2810689c0b1,_hq⟩,⟨0x6c042288201cd1c8824c330a838949063ce9bcd516b4120f2cad21e321c186a142c2a282610680e9c0b1,0x360211d673444040184610b512620a79cd4b6a2af2e1dcd4ca3c1c3a1816382a02282610689c0af,0x80850ec1848349306908220cc21e534e5a055a09ce2ca1e464442401816142a2810680a08f,0x32d14181494289339a32ca0a47310440b23450ce60663a562e5c4c4a52c⟩⟩⟩
private def epQCp1 : V64 Nat := ⟨⟨⟨0x46605120c240424ece4a12485,0x3011418249428d359a42cc0a47390542b25e50ce603a562e5c4c4a5248c,0x201968b0c30a30d2104e50e428b079272c89b4d41ee4120f2ca72206c7836321c6a04622c0226100a091,0x10141a4906022a30693052a6934c0ac7416744d27650ce60663a2e5c4c144a745248e⟩,⟨0x1808a4c124b1469a0d216605439c829ec42c23050ce60663a562e5c4c4a2a48d,0x2e3085ac92a2d1909bcd49023cc184200ea10673053a0a102ca5ece6032562e5c4a2c2a02121052240b1,0xc22d4495161874d66a01686108040c7488439e298f720a102cad420ce6066562e5c4a2c02105268240b1,0x1845a49226b34e40c77188498298e78853da0802086a6102cad8d62058661c562e5c54380252680a091⟩,⟨0x22a05660c6306141c49c200ef104590e48a54d86a0f6a0a102cada72206cce60326a044a2c021210240b1,0x171844204a0b2a2d18e9b0d486108040875083396298f7a0a312ca7620ce6066322e5c144a2c74121052240b2,0x5c7bc829832d4491168c74d86a0308401d2208e58a6612102ca30ce606632562e5c4a2c2a022810240b1,_hr⟩,⟨0x5a611270a80c2100e60e438e8116a24a32cf31a9411ee2caded0326e562e542c2a02121052240b0,(_x2 _hr 214 0x300000000003 109 0x460803),0x2d0c232d1718749e2a0201cc1c861d022d4490f29a94120f2ca5878d0326e562e54622c2a021052240b1,0x6105a32d17187146100e60e430ab51244de6a0849e54120f2ca6c78d0326e562e6a622c2a022610240b1⟩⟩,⟨⟨0xc22d6495171884da6a4179033cc184200ea10873053a0a102cace90e032562e5c4a2c2a02105268240b1,0x5c18465a2d310290201cc1c871d022d4494f31a9411ee2cad064326e562e622c2a02261052240b0,0xc20c20b0200e439a2a0c29033ce5ac931aa4dc819f6a0384c12e4cae2326e562e5c2c2a0226105268240b0,(_x2 _hq 284 0x80f 47 0x1036501af186100000600000001011800009c00f8ec9c0c5)⟩,⟨0xc22d04943502910240c200e4398298d39eb5ad2cad4201c6e562e2c021052680c0ae,0x41a49cb20c2454618518ee39e215359a83d8080208696102cad8d67220e6641c6a0462380226680a091,0x611840a5071270803bc41964394295159864d86a0f6a0a102cada7220e664326e6a04622c021068240b1,0x61061056100721cc14e615369a941e4a08196a3dc81a17490b0c0cf4ca762066326e2e5c142c7426105268240b1⟩,⟨0xc230815a2d310290201cc1c871d6a24a7b8831a9411ee2ca3064326e562e622c2a02261068240b0,0xd408451040396390c3992611071272ca9b0d41ed411ee2ca722070321c6e6a042c0212100e9c0b0,0x805186208272c721cb83494166194410d49ec411cd2ca7620326e2e142c7410520e240a08f,0xb8f610630818451840396390e2ad4495168c8352a19ee2cace603032562e4a2c2a02282610240b0⟩,⟨0x5102c0c2100e50e430eb41241927ac829a7411ac2cad030326e562e2c2a02100e240ae,(_x2 _hq 284 0xf 47 0x1036501af1c610000060000000000dc00009c00f8ec9c0c5),0x368212062a0d58ec2d2491078ca3ca738430405075f951f0da8abcb84e6ca723c1c3a5a6e2e4c04382a0228109c0b1,0x3682130883893965204328f30401c66a45624b50cfc958dcb90e4ca761c3a5a6e2e4c142a021210529c0b0⟩⟩,⟨⟨0x100ab0d2104e60e428ab3923190428f21a6411ac2ca3282803e6e562e2c2a02100a08e,0x3202020a3051318344624e803e4a28489c7,0x200d83251818514e434d50eb2d078c911ce10810507b1b9ecd0b8d04ca78723c42403a5a6e2e4c0462382a020a092,0xd80848698341c498b20c93ca100711a8156929621f92b1bac0ee4ca7680403a5a6e2e4c142a0228109c0b0⟩,⟨0x402063091698649829cb40e93942141586148d2608cce8684564c4a2c105248249ae,0x309032d23ace6087082404c23cc49527188354819facb7d0c1ad4ca8ece86845a564c2c2a02105268240b0,0x1270c245e61c540200d6104e68e430eb5124218795381a9412302ca98648c86846e566a4c622c2a0210680a092,0x3923901306108659483a08144476a0ce849e562c1052249aa⟩,⟨0x308b39242063b4549ce10a928c31a83d60802086c5ef2caa6a41c2088845a564c380252680a090,0x807a88220b24c58c760a73902141486144c2ac7220ce86aa042ca80210249ad,0xe48e504e18421a0b24c5908420815449676ce86849e142c741052249ac,0x10e2cc3a4e50840da1044198e48d259853507b1033e2a7e98c80d4ca803e208886845a6e564c2c02100a090⟩,⟨0x118c644a608801e44262346030ce4a2a287,0x120c044c60c809e544624e30ce4a2a28487,0x3da4106522b30a924530ee2d048c1006c082208d3a09ef2caae7c1c7836a2845a54622a02100a090,0x1006122a30a920530eb38e2101486146b2b060ce88864c4a2c1048249ac⟩⟩,⟨⟨0x807b8828c24204a0b222f30e930548ea396218168614702766030ce8886844c144a2c2a741048249b1,0x120c044a60c809e644627e60ce4a2a28487,0x24e1848bcc38a80401a8209cd1c861d69248430f29ab4120f2ca64a286845a6e564c622c2a0210680a091,(_x0 (_x0 (_x0 _hh 277 0x6b1821ac60801) 222 0x1) 117 0x746363)⟩,⟨(_x0 (_x0 (_x0 _hh 277 0x6b1821ac60801) 222 0x1) 117 0x747461),0xc20b8200e339a298b490c3ca32917987490490d5a444396ea78c84f4ca64d086845a6e564c622c2a021052240b1,0x610583211698649c29c201cb1c8515ef2085a8919a94120f2ca7ca278d086845a6e54622c2a0210240b1,0x613dc410b38ea3962142088132091a4c30c6a5033e2a7e98c9ad4ca7ed08886845a6e564c2c2a0210240b0⟩,⟨0x4061082a0e250599268a91d83083504110679cd5a09ef2ca728aaa5a6e54042a02281210480a090,_hs,(_x0 _ho 135 0xb5046258f35f3125554cac2298924c52496000000754d400001d),(_x2 _hp 135 0x4038000000000101e4b49300031a524638000001d 25 0x11241e0914153)⟩,⟨0xc155e59c348e56b2c1a4841c49820082216794d52e2a1f2bc52c08e4caea76b8b2845a6e4ce8142a281210680b1,0x178c255c59c920611d842cf28401069c0d4a4a3107358e5b9b4b0d04ca66ceeec4b2845a5c4cec2c2a021068240b2,0x5c60881aad2ce490751cc10c100308c93ca9bcd43868569f8916f4ca70ceeec4b2846e6aec2c2a022812100b1,_ht⟩⟩⟩
private def epQCp2 : V64 Nat := ⟨⟨⟨_hu,0x22d182618161023c883c939634a02a0759ce10a6a8200696312caf8f6f44ed0aa5a6e54044a382a0228480b2,(_x2 _ht 227 0x50840316488a30c9280b3c6279edb 53 0x515000000007c00003b),0x3082f080388e68a555c59c9190b3c8325181864906a9cb753c64ce1a304ca78d0eec4b2845a6e4cec622c2a0210240b2⟩,⟨0x304348ec080208e716d306494859e64906a9af189bdb1ff18fc7e0b82d88d6cac6b8b2845a6e4c382a02281210680b0,0xa482b104100308e41468309318534e5a0651ed5ce300201ece1afe1816141210fc0c240af,0xb294a4184a08302b080208308e435230ce68a75ce300d41ecefe2e142c2a0010480c240af,0x118c544c608801e44262603430ce4a2a287⟩,⟨0xce45e61c5182c080184e58e430ab214a41a4a0829a960f30064341ece32fe2e14622c2a002610240b1,0xcd054100308e2152730b1948416498821a7475d2fb02dcd50036d81ece1afe2e14382a0010240af,0x29282c930ee0c20886522c30a69cb408339e290f6840610300d44620781ec8fe181614622c0c9c240b1,0x29082c9282a1928b0c21a62ce7b4200a21dc73c41861610300d84620781ed0c8fe18161462380e240b1⟩,⟨0x292830930610443291698534e5a0200ef10672c521ee6103007a20781e32c8fe181614622c109c240b1,0x5290712605a32d189854a429cb11ef2069c0d40e9398210300416733005060cc301ed032c8fe2e5c4c144a2c2a0010254,0x14b0c2089178cd30c4107620e24e794d496a08020d280a863130058781ec902fe18165414622a28109c240b2,0xc30c20891718714a100e60e4312a5a0d2506a4b51ef4120f30104641e32fe181614622c2610689c240b1⟩⟩,⟨⟨0x60cb226f3507c0828e939821830841102a520e24e32d034631697ec9af50106cc1ed032c8fe2e5c142c2a002610240b2,0xb21490c20890592720a3b0d408339a298650405ce300d4461ec8fe2e142c2a000c9c240af,0x14a41a49c51183058410f2a6e3505a4658401de74043061631300d846d21ed0c8fe186a14382a28260e240b2,0xa58610448389423119861c821e54de6a4b50401e020ce68a6652300607ad21e32c8fe186a144a2c2a28109c240b3⟩,⟨0x184110cd4626205204039c390e3a98414f320f2529c0d516b4125130064d21e32c8fe186a14622c2a2826109c240b3,0x52c3082241e4a0829e61486a4b50ed08020c661ce611d74bec0ef5001e3c3ac8fe181614382a2826109c240b1,(_x2 _hr 214 0x300000000003 111 0x505),0xc329a5b0931043ce1841104045e625381aa1d6214e70a86313005e4e3308562e5c4a2c2a021052489c240b2⟩,⟨(_x0 _hm 40 0xd518f688285a514f158790b034900611d640e80001236a68d3bad2740a18603a3a5),_hv,(_x0 _hv 37 0xb1419a93cd58214660bc40b497ccf6cf581d00200c00000000bd0a113e9d931b080000003b1c21),0x6214d4204ac3082208020c72a2e314418f41674de6b0e88a9652300d472704f086a044a2c2a022810480c9c240b3⟩,⟨0x308a62102528b4c41033cc595379ab048101270aa1e274843861673300d8d67270584f086a54044a382a02285248240b4,0x184110c3452619258a71d47204284440b2dcda4e324c4a2c10489c249ac,0x4103082230c9445584039c391259865350812a3d059d379ac41251300de727033086a54042c2a02281052489c240b3,0x82061044619278ab0807387224b84095167186534f41ac630300765833082e54142c2a74281052489c240b2⟩⟩,⟨⟨(_x0 _hr 111 0x1185c7),0xc32985ac930610441008222e3109c0d48ea10a734539ef631300e020603308562e5c4a2c021052489c240b2,(_x0 _hm 40 0xd518868a285070470d2d9c26820046e00109ae0001236a96eced8c0c78101e3a3a5),_hw⟩,⟨(_x0 _hv 37 0x2712109b846a7021618de40ee002004558742925a8ac000000bd2906080000222c2f33033b1c21),(_x0 _hw 53 0x66c80348220e38ee7857a4e3548b8ac86e29e5aca50000009e095c09b832931b272703),0xc2088200e539c2a4c326f3545b0858c329a7a093a27e97f68481a0f500e23308562e5c2c2a02261052489c240b1,0x184110cb2945a49310345861c771a8080210529ed5ef3010a20646f08562e62022610529c240b0⟩,⟨(_x2 _hw 263 0x3 102 0xc00000000031b107),_hx,_hy,0x184110c32965a8930401dc211361a83da41cc48a55ef3010a305f08562e5c2a022610489c240b0⟩,⟨(_x2 _hw 263 0x3 102 0xc00000000026b187),(_x0 (_x0 (_x0 (_x0 _hx 332 0x1) 213 0x1d67889496524619) 128 0x60000001) 37 0x2f291b21),(_x0 (_x0 (_x0 _hy 313 0x1) 258 0x1) 117 0x4f37),0x19c528b49254de69c16840204184719cb14c620f6206844fd2fed08f5006634ce203308562e5c2c02261052240b1⟩⟩,⟨⟨0x19c5250612705a100410611c6610b2a6f350728531eb6103007034ce722033086a042c0212100c240b1,_hz,_hA,_hB⟩,⟨_hC,_hD,_hE,(_x0 _hw 61 0x203c8220e38ec2dfc88e14c62c2b10c74e43c00000000ae544a000a0000002433)⟩,⟨0x184110cb45a619288a808073072147529081272c89b8d49ef412513005872206c78326f086a5404622c02109c240b3,0x308221868b8c48a60807347220b84095167298410d59ef63030076207833082e14622c74261052489c240b2,_hF,(_x0 _hm 37 0x6a8c4345144838238686cc134640ac088b2073800091b5776941c6063c080f091409)⟩,⟨(_x2 _hw 263 0x3 110 0xc0000000002693),(_x0 _hv 46 0x1389084dce60a41471d6385ab3e77887a80d00000003c000005e84829f800011161799818a17),(_x0 _hw 53 0x66c80348220e38ee7857a4e3548b8ac86e29e5aca5000000b9094009b832931b272703),0x30822196528b492520c8b0c38ed350100418a45ce3010a646f08562e622a0226109c240af⟩⟩⟩
private def epQCp3 : V64 Nat := ⟨⟨⟨(_x2 _hw 264 0x200001 102 0xc000000000789105),(_x0 (_x0 (_x0 _hx 213 0x801000000000001d47889496524619) 117 0x30000002337) 37 0x2f291b21),(_x0 (_x0 (_x0 _hy 313 0x1) 258 0x1) 117 0xf32b),0x3d841816984146100309cb1c8714ce2945a4929a85ee30034ce303308562e2c2a02282610240b0⟩,⟨(_x0 _hz 94 0x1707),(_x0 _hA 94 0x1707),(_x0 _hB 94 0x1707),(_x0 _hC 86 0x1707)⟩,⟨(_x0 _hD 110 0x1707),(_x0 _hE 94 0x1707),(_x0 _hw 61 0x203c8220e38ec2dfc88e14c62c2b10c74e43c00000000ae544a2e040000002433),0x184110cb45a619288a808073072147529081272c89b8d49ef4125130058727c7078326f086a5404622c02109c240b3⟩,⟨0x6104430d1718914a100e68e44130792a2cc530839ab60f300767833082e14622c2a742610489c240b1,(_x0 _hF 109 0xb427),0x610449b8d41ed20a5a878189458318a592408020d278a76313010a590e7e7908562e5c54622a02109c240b2,(_x0 (_x0 (_x0 _hv 315 0x1) 238 0x1) 117 0x61f)⟩⟩,⟨⟨(_x0 _hv 46 0x1389084dce60a41471d6385ab3e77887a80d00000003c000005e84d88c000011161799818a17),(_x2 _hw 264 0x200001 103 0x60000000003ec881),(_x0 (_x0 (_x0 _hx 213 0x801000000000001d47889496524619) 121 0x3000000971) 37 0x2f291b21),(_x0 (_x0 (_x0 _hy 313 0x1) 258 0x1) 117 0xf99f)⟩,⟨0xc42965a8931070c2088200831ca6a4e60a85ad300d508562e2c2a0210480c9c240ae,0x6114b41c4a4b326d3547b083825080290779d01101858cb9dc2b070500d8d673147f086a04382a0228261048240b2,0x184110c3454619258a71d27204284440b25060da324c4a2c10489c249ac,0x1868bcc48610449485584039c39104a9a844951053ce599381ac412723005873147833086a5404622c2a022810489c240b4⟩,⟨(_x0 _hw 46 0x3000004655269a545c4b4d608b38a7d8b60ac5901180000000007c84dc1643118b980109),0xc2088200e41567306194a2d2494831a8475d2fb03dac5003c3b08562e382a0210489c240ae,_hG,(_x0 _hG 126 0xb81)⟩,⟨0x30822080394e78a82d64386194c460625251e724c6b539c3a064481a305006486845b08564c622c2a021052489c240b2,0x61a2f31094054861044100e70e4392a596a24a434f31ac630300a27886845b085654622c2a0210489c240b2,0x3082230a93c5504039c39124a0c5b46194b24e7a0d620a0f3008a86845b08542c2a02281210489c240b1,_hH⟩⟩,⟨⟨0x5605a061861044395cda94430c2a493cc83c939ab08021162230300ea76b8b2845b084ce8142a2810489c240b2,0x184110401ca74054aaf2d44386194c30c92cf412735a800e214d8922230500f0ee845b084cec2c2a02281052489c240b2,(_x0 _hv 39 0xe0f85124f356594e23540964983f88224a16c3480205e000003e909300132a6c4a09ccc2450547),0x184110404204a8b38e539e2a4870c3298619259e835a800e214d8922230500fac4845b084c142c2a74281052489c240b2⟩,⟨(_x2 _hu 171 0x400001 85 0x4947),(_x2 _hu 171 0x400001 87 0xc6b),0xc2088768401087386194a55e5a09290c3cc940c49ab429d2fb03e3050118eec4b2845b084cec2c2a0210489c240b2,0x30d181884a22a830822080738721c952d5796924a434f31ac6513011a92eec4845b0854ec622c2a0210489c240b3⟩,⟨0x308221948b4c324e150100e60e428ea4a1024e590d59ef41230300f67d1c64c45a6f085404622c02109c240b2,0x61044101081292cc394e70a821a30ca59e749e628d6227e97f68481a30500fac0c4845b084c142c2a741052489c240b2,0xc2088200e439a29d571682187986194a24a93cc49ab44fd2ff6d081a305007ec0eec4845b084cec2c2a0210489c240b2,0x908d0a63403266c25a5c4⟩,⟨0x184110cb45a619270a808073072147529089272c89bcd49f041251300f67c70c278c46f086a5404622c02109c240b3,0x184110404224a8b30e539e2a0870c32988c0c4a4b3ce6b539c3a064481a51500fa78c4845b084c14622c2a741052489c240b3,0x61044100721cd14eab8b410c3cc30ca59254a2625379aa44fd2ff6d081a51500f27e70eec485086a4cec2c2a0210489c240b3,0xf79070c2088c2a50152100e68e4412b60c3296499371aa61230300f87e70c485086a542c2a022810489c240b2⟩⟩,⟨⟨(_x0 _hH 125 0x4239),0x83c94166186184110e5736a510c30a924f39ab0802116220f300fab8b2845b084c142a022810489c240b1,0x620200c482c938a31d4104429863505a4f6209ad31e201e1a1816141210680e240a08e,(_x0 _h1 94 0x800000000118230060000000001c001612c8000004f01808b81)⟩,⟨0x80310eb39c21c2098420a799069281986a4b526e84b2e1dee51e3c1e1a3a181614382a2826109c0a090,0xc245c625278aa04a100309cd1c8825033ce5b0931ab4120f31e584e32562e544a2c2a0212105248240b1,(_x0 _h4 134 0x418d271c649b895161b6f4beba4ae18e796f5219e8f2230004f),(_x0 _h5 126 0x61c341f73da881416e4f13465690a4e4e2d48c24ba90004f)⟩,⟨0xc03251598249828d351a42cc09c7410542c2506066343a6e562e5c4c4a5224d,(_x2 _hi 282 0x185d33d800010821 95 0x76c61301739611e0000027981f03969a4f),(_x2 _h7 198 0x126ba62582142100000000000604f1063 134 0x4f),0x80208821961a471a0e24e610b29ca14c9b0d41ed5ef31e72207034326e6a042c0212100c0a090⟩,⟨0x1069282cc080310cb106410208e539429cd49ec5ce31e762034322e142c7410520c240a08f,(_x0 _ha 118 0x30237612a3cf60e010a974966093c9f93e573d860004f),0x41a49c310ee040104418cb452618521654d46a0f6209ef31e467220366c786a0462022610240a090,(_x0 _hc 77 0x642ec6ae886d3469b2f26fc49de9a08d9260e7ef289a6e0009e00000000002525)⟩⟩⟩
private def epQCp4 : V64 Nat := ⟨⟨⟨(_x0 _hd 101 0x61c371d13ba881416e4f1746529884a983647a62a5bd7a0009e00002525),0x1868b4c48a5040104311cc1c88256b24c7b8839aa411ee31e307832562e622c2a02261048240a090,0x80828a93583b4b51e7186498311ce11010512b7132ef9ba12cb88d71e3c3a5a562e4c382a022810489c0a090,(_x0 _hh 134 0x4f)⟩,⟨0x22d184620121053ce185079292cc938550ec08020cd5a0a1031e728a4eaa5a54044a2a0228121048240b1,(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 117 0x9e7461),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 122 0x4f063),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 119 0x27b51f)⟩,⟨(_x0 _h4 79 0x80228e580112a345682cb494677e99909aeb2cce5c7d39d8583ee7a85b16c18f0205),0x200c430d1618749a2a4209cb1c86260f250594d51ee4120f31e7220be92865a5404622c021068240a091,_hI,0x100621868b0c3a4d152104e58e4313081282ca9b8d51ef4123031e7220989464866a5404622c021068240a092⟩,⟨(_xL _hI 19 1 0x60000036a6d20000180078adb273e78354ec305fa4de20628572a1b1abd96991e5591203645049),(_x0 _hj 134 0x1ee78ff52186036356b4395fcc249900ba7a9c1a3c4b59618c0004f),(_x2 _hk 263 0x10821 134 0x4f),(_x2 _hl 321 0x1 101 0xc008000000000180009e5d046e37)⟩⟩,⟨⟨_hJ,_hK,_hL,(_x0 _hm 134 0x4f)⟩,⟨(_x0 _hs 125 0xeac9),0x908d0a634032bb265a5c4,(_xR _hn 9 0 0x630a40c425f18fad3a84477c8de2d82c5d792260093617693f3),(_x0 _ho 134 0x10a07e800004f)⟩,⟨(_x0 _hp 134 0x2029e04e9eb2a54c0e58feac53917c5205ac4d2a18a48d0004f),0x1848bcc402420a838949660c2395acc9479cd5840106a1a0f31e4e76b2845a4c144a2a0228121048240b1,0xc35605a0100621cad662f30c924859e541c49cd5041108a1a3031eea7876b8b2845a4ce814622a1068240a092,(_x0 _h4 77 0x20082180537bfcd4339b453862815fe28efb35e2a5bc764aa6a6d4fb9e50587b693a0853)⟩,⟨_hM,(_x0 _hk 62 0x4018875090690f75a332e314791302cf68edce5d52516ffeb282001cf28b68f8db783060005),(_x2 _h0 198 0x1582b 109 0x85),(_xL _h1 2 4 0x23e56ba0e4faf06696449c820088be50b4222d)⟩⟩,⟨⟨(_x2 _h2 199 0x608c1 109 0x85),0x750cb30440cf220d24c738429a72d0100363efac9426fd7796ab82d7283c1e1c1a3ac8181614382a2826100b0,0x16220e78d061241d6220d28c9154080208665ad3281e4644352a80402e142a000a08e,_hN⟩,⟨0x309031848b4c482549e2a8201ce1c8826703565b0f39266303287058324e2e6a544a2c2a0228105248240b2,0xda085170c2310410549ab1d85a8f312539e21c2020a11d5114c06f5283c4e1c3a5a2e4c4a382a022810489c0b1,(_x2 _h4 285 0x920e311612883 133 0x85),(_x0 _h5 125 0xc3c74d7eed5962c4d45e268cad2149c9c5a9184975200085)⟩,⟨(_x2 _h6 284 0x1231ca23427105 133 0x85),(_x0 _h7 133 0x61e7a65ea6cee468ad2f134652b9216dc3d4d46fb0fb3a00085),(_x2 _h8 227 0x16294f1c60a4548a251e71 125 0x85),(_x2 _h9 206 0x2d45a8618c3 117 0x85)⟩,⟨(_xL _ha 2 0 0x23ef9ba0f0e4fb0e969c820a88be50b4222b3),(_x0 _hb 125 0x85),(_x2 _hc 295 0x8b994907 133 0x85),(_x0 _hd 133 0x61e3a69b706cb1626a2f1346529884a983647a62a5bd7a00085)⟩⟩,⟨⟨(_x0 _he 125 0x254511450650d61a0e20e12886b0c186658c00002005bc00c0085),(_xR _hf 8 0 0x21d3da5e0c46044a5644084e06282436342e031),0x101ed210618528620827307224930cb5927354a19cd3287e32562e2c2a0228261048240a08f,0x7387382c0801b4c416a356424f30c224aa19b10b21f18466b09047de7830b02c9283c1c3a5a562e4c382a022810489c0b0⟩,⟨(_x0 _hg 109 0x82f9969612f17426a6c5cda7eb452013db73200085),0x10d0d8084c20a83543acb49e624a308e7087080c23e3aa22ac86e5283c42403a5a2e4c382a022810489c0b0,(_x0 _hh 133 0x85),_hO⟩,⟨(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 117 0x857461),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 122 0x42863),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 119 0x21751f),(_x0 _h4 79 0x100620803137bbc90b6037fe9baccabe38d32e5794731e5ad99db53ee1685b16c18f0205)⟩,⟨(_x0 _hk 120 0xc386a3e7062d1a54481a8bc4d19ba24f4ba61f0a082ea40010ada3),(_x0 _hi 141 0x30e2a8541f33a6951206a2f13466e89392a987c28d6915f5a00085),(_x0 _hj 133 0x1dc53cd01f371ec05416d0288b7698112bf7097a45ba3a8b6d21600085),(_x0 _hk 133 0x61c351e38316cd2a240d45e268cdd127a5d30f8504175200085)⟩⟩⟩
private def epQCp5 : V64 Nat := ⟨⟨⟨(_x0 (_x0 (_x0 _hl 321 0x1) 211 0x3) 101 0x100008500596e37),(_xR _hJ 7 0 0x22452e8d1298cecf3c77a70eb06ae8f1521404433),(_xL _hK 13 0 0x53ae20cb0ab12b2927b0ae0dce93df09cf6c6f002114c9460b1),(_xR _hL 8 0 0x21d3db7a52942402de0c02364e062812342e031)⟩,⟨(_x0 _hm 133 0x85),0x24f1828c0c28a70dc0a1069262c43ac851e33527304204063132864b61c72b4b8845a6e4c0462382a02680b2,(_x0 (_x0 (_x0 _ho 246 0x16a08c4b000000000aa995981) 133 0x72cde0000085) 17 0x1),(_x0 _hp 133 0xc694a18e00000085)⟩,⟨_hP,_hQ,_hR,0x6122e31009082a0f252598308e56b2f3a4a08020cd5a0a0f328fa4eb2845a4c144a2a0228121048240b1⟩,⟨0x806122f30c40d270a82cec546b3ca834939a90822116220f32860c076b8b2845a4c144a2a1052480a091,(_x0 _h6 61 0x3e8086414a28af594a7dfa26583edb23c006188fce0c0f88502084640693a082f27),_hS,(_x2 _hM 265 0x24849 141 0x1d3fcda21f515001b)⟩⟩,⟨⟨(_x0 _hk 62 0x4018875090690f75a332e314791302cf68edce5d52a12cfeb282001c2a8b68f8db783060005),(_x0 _h0 109 0x2b056000a602219e68400000087),(_x0 _h1 94 0x81f7fd53ec3d511661bbd01621ab91bcf5b3b8fa2b0004381808b81),0x1d432cc11033c8834931a72d0738428400d8c51521626f989044b82d72c3c1e1c1a3ac8181614382a2826100b0⟩,⟨(_x0 _h3 117 0x420a215a30c920c135a0000000087),(_x0 _hN 134 0x1),0x309031848b4c4a4f154094201ce1c8825e74e06acb61264123032c7058324e2e6a544a2c2a0228105248240b2,0x45c308c406d042410549ab1d85a8f312539e21c203090a134b86f52c3c4e1c3a5a2e4c4a382a022810489c0b1⟩,⟨(_x2 _h4 285 0x920e311612883 133 0x87),(_x2 _h5 235 0x1073a425821811823 125 0x87),(_x0 _hi 95 0xe345abb5d292146422400003000000076c61301739611e0000021d81f0adfda4f),(_x2 _h7 198 0x38c002ec74c4b04280000000000604f1063 133 0x87)⟩,⟨(_x2 _h8 227 0x16294f1c60a4548a251e71 125 0x87),(_x0 _h9 117 0x5a851142000294a616300000000000087),(_x2 _ha 223 0x11823 117 0x2ca5940000087),(_x0 _hb 125 0x87)⟩⟩,⟨⟨(_x2 _hc 297 0x760000003b 133 0x87),(_x2 _hd 254 0x1063a525e21811823 133 0x87),(_x0 _he 125 0x254511450650d679c4118f1963a8659027c80000341c5000c0087),(_x0 _hf 93 0x210af1dc01c0000000000400000211b4bc714623000000000870623022517)⟩,⟨0x368212082a0d58ec2d27986112539c21c203f787a65411fc9b0d0c06d72c3c1c3a5a562e4c382a022810489c0b0,(_x2 _hg 233 0x22c4582805 109 0x1aa09879800000087),0x434360213082a0d50eb2d27986112539c21c202f90a134b86e52c3c42403a5a2e4c382a022810489c0b0,(_x0 _hh 133 0x87)⟩,⟨(_xL _hO 7 0 0x1020971537ad1b876d4456215f2b16211a344d831),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 117 0x877461),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 122 0x43863),(_x0 (_x0 (_x0 _hh 277 0x1) 222 0x1) 119 0x21f51f)⟩,⟨(_x0 _h4 79 0x100620803137bbc90b60376c89eccabe38d32e5791ee1d1f2ba0503ee1e85b16c18f0205),0xc430d1698849c2a410041398390e5a085ac931aa3dea1a0f32c20be9286845a54622c02105268240a091,(_x2 _hI 335 0x11823 133 0x2b0560000000004396e300000000019),0x621868b4c424e152080209cc1c872d042d6499379aa3e0a1a3032c2098946486846a54622c02105268240a092⟩⟩,⟨⟨0x200c4104719cc14c5a8859e549a6209222e18e9bcd4a42e98769081a3052c3098648c8684566a4c622c2a0210240a092,(_x0 _hj 133 0xee19eab29dd97cc44430029daa31dca7852561296668d0f6521600087),(_x2 _hk 263 0x10821 133 0x87),(_x0 (_x0 (_x0 _hl 321 0x1) 211 0x3) 101 0x100008700596e37)⟩,⟨(_x0 _hJ 141 0x3dbf99259d5623b07d435ad2d30008c903137fb354515ac4600019),(_xL _hK 13 0 0x53ae39eb61312b2923b0ae0dce93df09cf6c6f002114c9460b1),(_x0 _hL 133 0x19),(_x0 _hm 133 0x87)⟩,⟨(_xL _hs 1 0 0x23e116b8482497ddc9d78ceeb2d40c487e06b81d3),(_x2 _hn 303 0x978d607f24488447 149 0x87),(_x0 (_x0 (_x0 _ho 314 0x16a08c4b) 133 0x20d8490000087) 17 0x1),(_x0 _hp 133 0x1d6bad000000c694a18e00000087)⟩,⟨(_x2 _hP 364 0x176aed 142 0x71e120000001),(_x0 _hQ 142 0x1),(_x0 _hR 142 0x1),0x6122e31009082a0f252598308e56b2f3a4a08020cd5a0a0f32cfa4eb2845a4c144a2a0228121048240b1⟩⟩⟩
private def epQCp6 : V64 Nat := ⟨⟨⟨0x100621d8104421d02065ac669e545e61d24a0e2506a98b5db1646e1a3052cf07876b8b2845a4c14622c2a1052240a092,0x308221868bcc324e1503acb610a3c8834939a93a02142020a3132cf460c076b8b2845a4c144a382a489c240b2,(_x0 _h6 61 0x3e8086414a28af594a7dfa26583edb23c006188fce0c0f88702084640693a082f27),(_x2 _hS 309 0x1fe70c7f9c3 142 0xb35931eb0004fe92e00000001)⟩,⟨(_x0 _hM 141 0x6014c30c97a523f1fc5df3140c2c35b5677537a417ef544fdbc1f5150019),(_x0 _hk 62 0x100621e8c13da986dac185879ee62f2533807fbd2d731acd2280001c3a8b68f8db783060005),0xf110140232ea8523,0x204a20731cb106928c2a2918809d042a4d4506132c9304c4a2c52480cc⟩,⟨0x162418495179844a0298188ea3a420d471073da6a0201490d681a763e28cc032538d8ce506133361e1c1aff35304c144a3800fc0b4,0x1059242c40c06488145c60d278a50803c5469063d869c3514865233846d0506133361e1cc8ff35304c144a000c0b3,0x83092962062329179844a0298791cb10618020a8e20e7b4d41496733387ad0506133361e32c8ff35304c144a2c0010254,0x30c358211041007220c250594e70a73da418d494a5ef338d5361e1cff34142ca80010680c9c0b0⟩,⟨0x98cc0a424032cc593a544,0x1071280da0846123030e40cb20ec4e22a4e78863ca100d514b652338d278d81e1d02ff353c146238a80028689c0b3,0x20d250590360213e0414758c245c61c519cf10c100d494a63133820d8641e1d02ff34146238a80026689c0b2,0x308221868bcc48a5080734722095990712a3e041cd594c4123033830641e32ff3414622ca8002610689c240b2⟩⟩,⟨⟨0x28e0d6084f688220a73c72a0d30d061272c8100d494a60f338d541361e1cff353e142ca800680c9c0b1,0x6d04230d071292cc288c210551e3a8e80883ce100d594c631338d9401e1cff353e1438a8002826680e9c0b2,0x6196424a1b0108a21d6428e68873cc100d41495ce3383c1c3b02ff3438a80200680e9c0af,0x309069251d822cb190a51c298101e408269c349485ef339421e472a8040ff353014a800680a090⟩,⟨0x144391419004243474444433e5,0x309061252c6080850ab51a398471e408269c349485ef33949441e444240ff353e14a800680a090,0x4042cc18c241c4987688c2c89bc539e50826a035149610338d21e472a8040ff353c14a80028680a091,0x201465a8938621d8104431053d06a46214b5ad3383b085734a8021052480e9c0a08e⟩,⟨0x308222085a472b17498200853ce6a06194a411ac338b2ab085734a8021052489c240ae,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩⟩,⟨⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩⟩,⟨⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩,⟨0x581019224232060402004,0x581019224232060402004,0x581019224232060402004,0x581019224232060402004⟩⟩⟩
private theorem epQOk : epCheckNEL epQArr epQCp0 [epQCp1,epQCp2,epQCp3,epQCp4,epQCp5,epQCp6] = true := rfl
private theorem ub4 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ) (idx:Nat):
 FQ.ApplyRows [i,b,v,k,r,e,w,a,c,j,G,f,t,q,aa,gg,ff,d,tt,u,z] (epDecRows epQArr (epGetC epQCp0 [epQCp1,epQCp2,epQCp3,epQCp4,epQCp5,epQCp6] idx)) :=
 FQ.curryRows _ _ (fun hs => epRefute _ epQArr epQCp0 [epQCp1,epQCp2,epQCp3,epQCp4,epQCp5,epQCp6] epQOk idx hs)
private theorem uit (w:ℤ):(0 <= -w-1) \/ (0 <= w):=by omega
private theorem udm (w:ℤ):(0 <= -w) \/ (0 <= w-1):=by omega
private theorem uj8 (w:ℤ):(0 <= -w+1) \/ (0 <= w-2):=by omega
private theorem uoF (w:ℤ):(0 <= -w+2) \/ (0 <= w-3):=by omega
private theorem uDdN (w:ℤ):(0 <= -w+3) \/ (0 <= w-4):=by omega
private theorem uAmP (w:ℤ):(0 <= -w+4) \/ (0 <= w-5):=by omega
private theorem uAPm (w:ℤ):(0 <= -w+5) \/ (0 <= w-6):=by omega
private theorem uAPn (w:ℤ):(0 <= -w+7) \/ (0 <= w-8):=by omega
private theorem uACF (w:ℤ):(0 <= -w+8) \/ (0 <= w-9):=by omega
private theorem uBOE (w:ℤ):(0 <= -w+9) \/ (0 <= w-10):=by omega
private theorem u5a (w:ℤ):(0 <= -w+10) \/ (0 <= w-11):=by omega
private theorem uAPh (w:ℤ):(0 <= -w+11) \/ (0 <= w-12):=by omega
private theorem u3C (w:ℤ):(0 <= -w+12) \/ (0 <= w-13):=by omega
private theorem u3D (w:ℤ):(0 <= -w+13) \/ (0 <= w-14):=by omega
private theorem u3E (w:ℤ):(0 <= -w+14) \/ (0 <= w-15):=by omega
private theorem ure (w:ℤ):(0 <= -w+15) \/ (0 <= w-16):=by omega
private theorem uDdL (w:ℤ):(0 <= -w+16) \/ (0 <= w-17):=by omega
private theorem uDdM (w:ℤ):(0 <= -w+29) \/ (0 <= w-30):=by omega
private theorem uDdO (w:ℤ):(0 <= -w+30) \/ (0 <= w-31):=by omega
private theorem uAPi (w:ℤ):(0 <= -w+31) \/ (0 <= w-32):=by omega
private theorem uAPj (w:ℤ):(0 <= -w+32) \/ (0 <= w-33):=by omega
private theorem uAPk (w:ℤ):(0 <= -w+38) \/ (0 <= w-39):=by omega
private theorem uAPl (w:ℤ):(0 <= -w+39) \/ (0 <= w-40):=by omega
private theorem uBj9 {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => _u 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => _u 1 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => _u 2 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => _u 3 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => _u 4 p.h0 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => _u 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => _u 0 p.h15 p.h17 p.h25 a51)
     (fun a51 => _u 6 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 .exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => _u 7 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => _u 8 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a41 a42 a43 bad))
     (fun a42 => _u 9 p.h2 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => _u 10 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => _u 11 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => _u 12 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => _u 13 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => _u 14 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => _u 15 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => _u 16 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => _u 17 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => _u 18 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => _u 19 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => _u 20 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => _u 21 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => _u 22 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => _u 23 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => _u 24 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => _u 25 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => _u 26 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => _u 27 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => _u 28 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => _u 29 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => _u 30 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => _u 31 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => _u 32 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => _u 33 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => _u 34 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => _u 35 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => _u 37 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => _u 38 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim p.vt
         (fun a50 => Or.elim (udm gg)
          (fun a51 => Or.elim (uAPl w)
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => _u 39 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => _u 40 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => _u 41 p.h3 p.h8 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a49 a51 a52 bad))
          (fun a51 => _u 42 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a51))
         (fun a50 => _u 43 p.h18 a47 a50.2.2.2.1))
        (fun a49 => _u 44 p.h0 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 45 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uAmP tt)
        (fun a49 => _u 46 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 p.h32 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => _u 47 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a49 bad)))
      (fun a47 => _u 48 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => _u 49 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => _u 50 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => _u 51 p.h0 p.h2 p.h8 p.h9 p.h11 p.h17 p.h18 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (uACF q)
       (fun a48 => _u 52 p.h0 p.h2 p.h3 p.h7 p.h11 p.h14 p.h18 p.h21 p.h22 p.h24 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a46 a47 a48 bad)
       (fun a48 => _u 53 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut0 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBj9
private theorem uBkA {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim p.vt
   (fun a42 => Or.elim (udm q)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => _u 0 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => Or.elim (uit ff)
       (fun a46 => _u 54 p.h12 p.h23 zz.1.2.2.2.2.2.1 a46)
       (fun a46 => _u 55 p.h0 p.h2 p.h6 p.h7 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 a42 a43 a44 a45 a46 bad))
      (fun a45 => Or.elim (udm tt)
       (fun a46 => Or.elim (udm ff)
        (fun a47 => Or.elim (udm d)
         (fun a48 => Or.elim (udm i)
          (fun a49 => _u 56 p.h2 p.h5 p.h15 p.h18 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.2.2 a42 a44 a45 a46 a47 a48 a49 bad)
          (fun a49 => _u 57 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 a49 bad))
         (fun a48 => _u 58 p.h2 p.h4 p.h7 p.h11 p.h14 p.h18 p.h21 p.h24 p.h28 p.h30 zz.1.2.1 a42 a43 a44 a45 a48 bad))
        (fun a47 => _u 59 p.h0 p.h2 p.h7 p.h11 p.h13 p.h18 p.h21 p.h22 p.h24 p.h30 p.h33 zz.1.2.1 a42 a43 a44 a47 bad))
       (fun a46 => _u 60 p.h2 p.h4 p.h6 p.h7 p.h11 p.h13 p.h14 p.h18 p.h21 p.h24 p.h31 zz.1.2.1 a42 a43 a44 a46 bad))))
    (fun a43 => _u 61 p.h2 p.h4 p.h7 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => _u 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => _u 0 p.h15 p.h17 p.h25 a51)
     (fun a51 => _u 62 p.h0 p.h2 p.h7 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.2.1 a48.2.2 a51 bad)))
 .exact Or.elim p.vt
   (fun a40 => Or.elim (udm q)
    (fun a41 => Or.elim (ure tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm i)
       (fun a44 => Or.elim (udm d)
        (fun a45 => Or.elim (udm e)
         (fun a46 => _u 63 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a46)
         (fun a46 => Or.elim (uit ff)
          (fun a47 => _u 64 p.h8 p.h12 p.h23 a44 a47)
          (fun a47 => Or.elim (u3E tt)
           (fun a48 => _u 65 p.h8 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a43 a44 a45 a48)
           (fun a48 => Or.elim (udm aa)
            (fun a49 => Or.elim (udm gg)
             (fun a50 => _u 66 p.h0 p.h2 p.h11 p.h13 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a46 a47 a48 a49 a50 bad)
             (fun a50 => _u 67 p.h8 p.h9 p.h16 p.h23 p.h24 p.h29 p.h32 p.h33 ll.2.2.2.2.2 a42 a43 a44 a45 a50))
            (fun a49 => _u 68 p.h8 p.h18 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a49)))))
        (fun a45 => Or.elim (u3E tt)
         (fun a46 => _u 69 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a43 a44 a46 bad)
         (fun a46 => Or.elim (udm aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uj8 w)
            (fun a49 => Or.elim (uit q)
             (fun a50 => _u 70 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 a47 a50 bad)
             (fun a50 => _u 71 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h28 p.h32 p.h33 ll.1 a40 a42 a45 a47 a49 a50 bad))
            (fun a49 => _u 72 p.h2 p.h3 p.h11 p.h12 p.h17 p.h21 p.h23 p.h25 p.h31 a41 a43 a44 a46 a47 a48 a49 bad))
           (fun a48 => _u 73 p.h2 p.h3 p.h9 p.h11 p.h12 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 a41 a42 a43 a44 a47 a48 bad))
          (fun a47 => _u 74 p.h2 p.h3 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a43 a44 a47 bad))))
       (fun a44 => Or.elim (uit ff)
        (fun a45 => Or.elim (uj8 d)
         (fun a46 => _u 75 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a42 a45 a46)
         (fun a46 => _u 76 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a46 bad))
        (fun a45 => Or.elim (u3E tt)
         (fun a46 => Or.elim (udm d)
          (fun a47 => _u 77 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a43 a46 a47)
          (fun a47 => _u 78 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a47 bad))
         (fun a46 => _u 79 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a46 bad))))
      (fun a43 => Or.elim (u3D tt)
       (fun a44 => Or.elim (uj8 ff)
        (fun a45 => Or.elim (udm i)
         (fun a46 => _u 80 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a44 a45 a46 bad)
         (fun a46 => _u 81 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a46 bad))
        (fun a45 => Or.elim (u3C tt)
         (fun a46 => _u 82 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.2.1 a41 a46 bad)
         (fun a46 => _u 83 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a45 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uj8 w)
          (fun a47 => Or.elim (uit q)
           (fun a48 => _u 84 p.h2 p.h5 p.h7 p.h9 p.h11 p.h17 p.h21 p.h33 ll.1 ll.2.2.2.1 a40 a45 a48 bad)
           (fun a48 => _u 85 p.h0 p.h2 p.h7 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 a40 a43 a44 a45 a46 a47 a48 bad))
          (fun a47 => _u 86 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.2.1 a41 a43 a44 a45 a46 a47 bad))
         (fun a46 => _u 87 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.2.1 a41 a42 a45 a46 bad))
        (fun a45 => _u 88 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => _u 89 p.h2 p.h4 p.h6 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a41 a42 a43 a44 bad)
       (fun a44 => _u 90 p.h0 p.h2 p.h3 p.h6 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 ll.2.2.2.1 a41 a43 a44 bad))
      (fun a43 => Or.elim (udm ff)
       (fun a44 => Or.elim (udm i)
        (fun a45 => _u 91 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h23 p.h33 ll.1 a41 a43 a44 a45 bad)
        (fun a45 => _u 92 p.h2 p.h3 p.h6 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))
       (fun a44 => _u 93 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a42 a44 bad))))
    (fun a41 => Or.elim (udm gg)
     (fun a42 => _u 94 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad)
     (fun a42 => _u 95 p.h2 p.h4 p.h9 p.h11 p.h12 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => _u 96 p.h0 p.h2 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => Or.elim (udm gg)
     (fun a47 => Or.elim (uit ff)
      (fun a48 => _u 97 p.h4 p.h8 p.h14 p.h23 a40.1 a40.2.2.1 a48)
      (fun a48 => _u 98 p.h0 p.h2 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 a47 a48 bad))
     (fun a47 => _u 99 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.1 a47 bad)))
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (u3D d)
    (fun a45 => Or.elim (udm i)
     (fun a46 => Or.elim (u3C d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 100 p.h1 p.h3 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48)
       (fun a48 => Or.elim (uAPh d)
        (fun a49 => _u 101 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad)
        (fun a49 => Or.elim (uAPm tt)
         (fun a50 => _u 31 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => _u 102 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a50 bad))))
      (fun a47 => Or.elim (udm aa)
       (fun a48 => Or.elim p.vt
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPk w)
          (fun a51 => Or.elim (uj8 q)
           (fun a52 => _u 103 p.h1 p.h3 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a52)
           (fun a52 => _u 104 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a48 a49 a51 a52 bad))
          (fun a51 => _u 105 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h25 hh.2.2.2.2.2.2.2.1 a44 a46 a48 a50 a51))
         (fun a50 => _u 106 p.h1 p.h3 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a50))
        (fun a49 => _u 107 p.h0 p.h2 p.h11 p.h17 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a48 a49.1 a49.2.2.1 bad))
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm e)
         (fun a50 => _u 108 p.h14 p.h18 p.h23 a46 a48 a49 a50)
         (fun a50 => Or.elim (uit ff)
          (fun a51 => _u 109 p.h8 p.h14 p.h18 p.h23 a46 a48 a51)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 aa)
            (fun a53 => Or.elim (udm gg)
             (fun a54 => Or.elim (uAPl w)
              (fun a55 => _u 110 p.h0 p.h2 p.h11 p.h17 p.h18 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 a51 a52 a53 a55 bad)
              (fun a55 => _u 111 p.h1 p.h3 p.h8 p.h11 p.h21 p.h23 p.h29 a44 a45 a46 a49 a55))
             (fun a54 => _u 112 p.h1 p.h3 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a54))
            (fun a53 => _u 113 p.h8 p.h14 p.h18 p.h23 a46 a49 a53))
           (fun a52 => _u 43 p.h18 a48 a52.2.2.2.1))))
        (fun a49 => _u 114 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a49 bad))))
     (fun a46 => Or.elim (uit ff)
      (fun a47 => _u 115 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a47 bad)
      (fun a47 => Or.elim (u3C d)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => _u 116 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => _u 117 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => _u 118 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => _u 119 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 a49 bad)))))
    (fun a45 => Or.elim (udm gg)
     (fun a46 => _u 120 p.h0 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46)))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => _u 121 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad)
      (fun a47 => _u 122 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => _u 123 p.h0 p.h2 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uACF q)
     (fun a46 => Or.elim (uoF z)
      (fun a47 => _u 124 p.h2 p.h7 p.h11 p.h12 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (udm i)
       (fun a48 => Or.elim (ure tt)
        (fun a49 => _u 125 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h32 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad)
        (fun a49 => _u 126 p.h2 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h26 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => Or.elim (uit ff)
        (fun a49 => Or.elim (uAPn q)
         (fun a50 => _u 127 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 bad)
         (fun a50 => Or.elim (uj8 gg)
          (fun a51 => Or.elim (uAPj d)
           (fun a52 => _u 128 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a52)
           (fun a52 => _u 129 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 a52 bad))
          (fun a51 => _u 130 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a51 bad)))
        (fun a49 => _u 131 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))))
     (fun a46 => _u 132 p.h2 p.h7 p.h11 p.h12 p.h14 p.h17 p.h18 p.h20 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 bad)))
theorem PointEven74.cut1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkA
private theorem uBkB {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim (udm q)
   (fun a42 => Or.elim (udm i)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => _u 0 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => _u 133 p.h2 p.h3 p.h5 p.h10 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => Or.elim (uit q)
       (fun a46 => _u 134 p.h2 p.h3 p.h5 p.h8 p.h11 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 a43 a44 a46 bad)
       (fun a46 => Or.elim (udm e)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => _u 135 p.h14 p.h18 p.h23 a43 a45 a47 a48)
         (fun a48 => _u 136 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h22 p.h24 p.h33 zz.1.2.2.2.1 a42 a43 a44 a47 a48 bad))
        (fun a47 => _u 137 p.h2 p.h3 p.h11 p.h15 p.h18 p.h20 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a46 a47 bad)))))
    (fun a43 => Or.elim (uit gg)
     (fun a44 => _u 0 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (uit ff)
      (fun a45 => _u 54 p.h12 p.h23 zz.1.2.2.2.2.2.1 a45)
      (fun a45 => Or.elim (udm aa)
       (fun a46 => Or.elim (udm w)
        (fun a47 => Or.elim (uit q)
         (fun a48 => _u 138 p.h2 p.h3 p.h4 p.h5 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a46 a47 a48 bad)
         (fun a48 => _u 139 p.h2 p.h3 p.h6 p.h20 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 bad))
        (fun a47 => _u 140 p.h2 p.h3 p.h4 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a45 a46 a47 bad))
       (fun a46 => Or.elim (udm tt)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => Or.elim (udm d)
          (fun a49 => _u 141 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a46 a47 a48 a49 bad)
          (fun a49 => _u 142 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h22 p.h24 p.h28 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a49 bad))
         (fun a48 => Or.elim (uoF aa)
          (fun a49 => _u 143 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 a42 a44 a48 a49 bad)
          (fun a49 => _u 144 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h24 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a47 a49 bad)))
        (fun a47 => Or.elim (udm w)
         (fun a48 => Or.elim (uit q)
          (fun a49 => _u 145 p.h2 p.h3 p.h4 p.h5 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a48 a49 bad)
          (fun a49 => _u 146 p.h2 p.h3 p.h6 p.h13 p.h14 p.h18 p.h20 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a47 a48 a49 bad))
         (fun a48 => Or.elim (udm ff)
          (fun a49 => _u 147 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h21 p.h23 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a48 a49 bad)
          (fun a49 => _u 148 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h21 p.h22 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a49 bad))))))))
   (fun a42 => Or.elim (uit gg)
    (fun a43 => _u 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => _u 149 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
 .exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => _u 7 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => Or.elim (ure tt)
      (fun a43 => Or.elim (uj8 d)
       (fun a44 => _u 150 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a41 a43 a44)
       (fun a44 => Or.elim (u3E tt)
        (fun a45 => _u 151 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a41 a45 bad)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uoF w)
          (fun a47 => _u 152 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a47 bad)
          (fun a47 => _u 153 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 bad))
         (fun a46 => _u 154 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a41 a43 a46 bad))))
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (uj8 w)
        (fun a45 => Or.elim (uit q)
         (fun a46 => _u 155 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a41 a43 a44 a46 bad)
         (fun a46 => _u 156 p.h2 p.h3 p.h8 p.h9 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => Or.elim (uj8 d)
         (fun a46 => _u 157 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a41 a45 a46)
         (fun a46 => _u 158 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h25 p.h28 p.h31 ll.2.2.1 a40 a43 a44 a46 bad)))
       (fun a44 => _u 159 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h28 p.h33 ll.2.2.1 a40 a42 a44 bad))))
    (fun a41 => Or.elim (u3E tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm d)
       (fun a44 => _u 160 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a42 a43 a44)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (u3D tt)
         (fun a46 => _u 161 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a45 a46 bad)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uoF w)
           (fun a48 => _u 162 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a42 a44 a45 a48 bad)
           (fun a48 => _u 163 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 a48 bad))
          (fun a47 => _u 164 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a43 a45 a47 bad)))
        (fun a45 => _u 165 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a43 a45 bad)))
      (fun a43 => Or.elim (u3C tt)
       (fun a44 => _u 166 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 bad)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uoF w)
          (fun a47 => _u 167 p.h2 p.h3 p.h4 p.h9 p.h11 p.h13 p.h17 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a43 a45 a47 bad)
          (fun a47 => _u 168 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a45 a46 a47 bad))
         (fun a46 => _u 169 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a46 bad))
        (fun a45 => Or.elim (u3D tt)
         (fun a46 => _u 170 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uoF w)
            (fun a49 => _u 171 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h32 p.h33 ll.1 ll.2.2.1 a42 a45 a49 bad)
            (fun a49 => _u 172 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a46 a47 a48 a49 bad))
           (fun a48 => _u 173 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a48 bad))
          (fun a47 => _u 174 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a47 bad))))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (uj8 w)
        (fun a45 => Or.elim (udm i)
         (fun a46 => Or.elim (udm e)
          (fun a47 => Or.elim (ure tt)
           (fun a48 => _u 175 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a46 a47 a48 bad)
           (fun a48 => _u 176 p.h2 p.h3 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a46 a47 a48 bad))
          (fun a47 => Or.elim (udm w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => _u 177 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => _u 178 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm d)
            (fun a49 => _u 179 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => _u 180 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 a47 a49 bad))))
         (fun a46 => Or.elim (uit q)
          (fun a47 => _u 181 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 bad)
          (fun a47 => _u 182 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a42 a43 a44 a45 a46 a47 bad)))
        (fun a45 => Or.elim (udm d)
         (fun a46 => _u 183 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a45 a46 bad)
         (fun a46 => _u 184 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a42 a43 a44 a46 bad)))
       (fun a44 => _u 185 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a43 a44 bad))
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => _u 186 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a43 a44 a45 a46)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uoF w)
            (fun a49 => _u 187 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a46 a49 bad)
            (fun a49 => _u 188 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a42 a47 a48 a49 bad))
           (fun a48 => _u 189 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a45 a48 bad))
          (fun a47 => _u 190 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a45 a47 bad)))
        (fun a45 => Or.elim (uoF aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uoF w)
           (fun a48 => _u 191 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a45 a48 bad)
           (fun a48 => _u 192 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a42 a45 a46 a47 a48 bad))
          (fun a47 => _u 193 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a47 bad))
         (fun a46 => _u 194 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a46 bad)))
       (fun a44 => Or.elim (uj8 aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uj8 w)
          (fun a47 => Or.elim (udm i)
           (fun a48 => Or.elim (udm e)
            (fun a49 => _u 195 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a40 a43 a48 a49 bad)
            (fun a49 => Or.elim (udm w)
             (fun a50 => Or.elim (uit q)
              (fun a51 => _u 196 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => _u 197 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 a50 a51 bad))
             (fun a50 => Or.elim (udm d)
              (fun a51 => _u 198 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => _u 199 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a44 a45 a46 a47 a48 a49 a51 bad))))
           (fun a48 => Or.elim (uit q)
            (fun a49 => _u 200 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 bad)
            (fun a49 => _u 201 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a44 a45 a46 a47 a48 a49 bad)))
          (fun a47 => Or.elim (udm d)
           (fun a48 => _u 202 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a47 a48 bad)
           (fun a48 => _u 203 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a44 a45 a46 a48 bad)))
         (fun a46 => _u 204 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a46 bad))
        (fun a45 => Or.elim (uDdL tt)
         (fun a46 => Or.elim (udm ff)
          (fun a47 => Or.elim (udm d)
           (fun a48 => _u 205 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a45 a46 a47 a48)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (uoF w)
             (fun a50 => _u 206 p.h2 p.h3 p.h4 p.h11 p.h17 p.h18 p.h22 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a41 a45 a46 a48 a50 bad)
             (fun a50 => _u 207 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a49 a50 bad))
            (fun a49 => _u 208 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a47 a49 bad)))
          (fun a47 => Or.elim (uDdN aa)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (uoF w)
             (fun a50 => _u 191 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a47 a50 bad)
             (fun a50 => _u 209 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a48 a49 a50 bad))
            (fun a49 => _u 210 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a49 bad))
           (fun a48 => _u 211 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a46 a48 bad)))
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uj8 w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => _u 212 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a49 bad)
            (fun a49 => _u 213 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h25 p.h31 ll.2.2.1 a45 a46 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm ff)
            (fun a49 => Or.elim (udm d)
             (fun a50 => _u 214 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a48 a49 a50)
             (fun a50 => _u 215 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a40 a41 a46 a47 a50 bad))
            (fun a49 => Or.elim (uoF w)
             (fun a50 => _u 191 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a49 a50 bad)
             (fun a50 => _u 216 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h25 p.h31 ll.2.2.1 a40 a46 a47 a50 bad))))
          (fun a47 => _u 204 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a47 bad))))))))
   (fun a40 => _u 217 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h20 p.h33 ll.1 ll.2.2.1 ll.2.2.2.2.2 a40 bad)
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (u3D d)
    (fun a45 => Or.elim (uit ff)
     (fun a46 => _u 218 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (u3C d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 219 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => _u 220 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 bad))
      (fun a47 => _u 221 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)))
    (fun a45 => _u 222 p.h2 p.h3 p.h4 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => _u 223 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 bad)
    (fun a45 => Or.elim (uACF q)
     (fun a46 => Or.elim (uoF z)
      (fun a47 => _u 224 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (uit ff)
       (fun a48 => Or.elim (uAPn q)
        (fun a49 => _u 225 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a49 bad)
        (fun a49 => Or.elim (uj8 gg)
         (fun a50 => Or.elim (uAPj d)
          (fun a51 => _u 128 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a48 a51)
          (fun a51 => _u 226 p.h2 p.h3 p.h4 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 bad))
         (fun a50 => _u 227 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 bad)))
       (fun a48 => Or.elim (uAPi d)
        (fun a49 => Or.elim (udm ff)
         (fun a50 => _u 228 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a50)
         (fun a50 => Or.elim (uDdO d)
          (fun a51 => Or.elim (uj8 ff)
           (fun a52 => _u 229 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a51 a52)
           (fun a52 => Or.elim (uDdM d)
            (fun a53 => _u 230 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a53 bad)
            (fun a53 => _u 231 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a52 a53 bad)))
          (fun a51 => Or.elim (uj8 aa)
           (fun a52 => Or.elim (uj8 gg)
            (fun a53 => _u 232 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 a46 a50 a51 a52 a53 bad)
            (fun a53 => _u 233 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a49 a53 bad))
           (fun a52 => _u 234 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a49 a52 bad))))
        (fun a49 => Or.elim (ure tt)
         (fun a50 => _u 235 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => Or.elim (uj8 aa)
          (fun a51 => Or.elim (uj8 gg)
           (fun a52 => _u 236 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 hh.2.2.1 hh.2.2.2.1 a46 a48 a49 a50 a51 a52 bad)
           (fun a52 => _u 237 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a48 a52 bad))
          (fun a51 => Or.elim (uAPj d)
           (fun a52 => _u 238 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a50 a51 a52 bad)
           (fun a52 => _u 239 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h28 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 a51 a52 bad)))))))
     (fun a46 => Or.elim (uj8 gg)
      (fun a47 => _u 240 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad)
      (fun a47 => _u 241 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a47 bad))))
theorem PointEven74.cut2 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkB
private theorem uBkC {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim (uit gg)
   (fun a42 => _u 0 p.h15 p.h17 p.h25 a42)
   (fun a42 => Or.elim (udm aa)
    (fun a43 => _u 242 p.h0 p.h2 p.h3 p.h6 p.h7 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 bad)
    (fun a43 => Or.elim (udm q)
     (fun a44 => _u 243 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => _u 244 p.h0 p.h2 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a44 bad)))
 .exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => _u 7 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => _u 245 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a40 a41 a42 bad))
    (fun a41 => Or.elim (u3E tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => _u 246 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a40 a42 a43 bad)
      (fun a43 => _u 247 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a43 bad))
     (fun a42 => Or.elim (udm e)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => _u 248 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a43 a44 a45 a46)
         (fun a46 => _u 249 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a40 a41 a42 a46 bad))
        (fun a45 => _u 250 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a42 a45 bad))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => _u 251 p.h0 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a43 a44 a45 a46 bad)
         (fun a46 => _u 252 p.h0 p.h2 p.h3 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a43 a45 a46 bad))
        (fun a45 => _u 253 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a40 a43 a45 bad)))
      (fun a43 => Or.elim (udm aa)
       (fun a44 => Or.elim (udm gg)
        (fun a45 => Or.elim (udm w)
         (fun a46 => _u 254 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 bad)
         (fun a46 => _u 255 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => _u 256 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a40 a41 a44 a45 bad))
       (fun a44 => _u 257 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a41 a44 bad)))))
   (fun a40 => _u 258 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 bad)
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => _u 259 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => _u 260 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => _u 261 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => _u 262 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => _u 263 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => _u 264 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => Or.elim (udm gg)
           (fun a52 => _u 265 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a44 a49 a50 a51 a52 bad)
           (fun a52 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a52))
          (fun a51 => _u 266 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => _u 31 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => Or.elim (udm gg)
          (fun a51 => _u 267 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 a44 a47 a48 a49 a50 a51 bad)
          (fun a51 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51))
         (fun a50 => _u 268 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => _u 33 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => _u 269 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => _u 35 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => _u 37 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => _u 270 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim (uj8 q)
           (fun a52 => _u 39 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a52)
           (fun a52 => Or.elim p.vt
            (fun a53 => _u 271 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad)
            (fun a53 => _u 43 p.h18 a47 a53.2.2.2.1)))
          (fun a51 => _u 272 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => _u 42 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => _u 273 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => _u 274 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 275 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uBOE d)
        (fun a49 => _u 276 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (uAmP tt)
         (fun a50 => _u 277 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => _u 278 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => _u 279 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => _u 280 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => _u 281 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (uACF q)
      (fun a47 => Or.elim (uoF z)
       (fun a48 => _u 282 p.h0 p.h2 p.h3 p.h7 p.h11 p.h18 p.h22 p.h24 p.h27 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a48 bad)
       (fun a48 => Or.elim (uAPi d)
        (fun a49 => _u 283 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a48 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => _u 235 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => _u 284 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a47 a48 a50 bad))))
      (fun a47 => _u 285 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad))))
theorem PointEven74.cut3 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkC
private theorem uBkD {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => _u 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => _u 286 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => _u 287 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => _u 288 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => _u 289 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => _u 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => _u 0 p.h15 p.h17 p.h25 a51)
     (fun a51 => _u 290 p.h0 p.h2 p.h15 p.h18 p.h24 p.h33 a42.2.1 a42.2.2.1 a42.2.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 .exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => _u 7 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => _u 291 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => _u 292 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => _u 293 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => _u 294 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => _u 295 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => _u 296 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => _u 297 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => _u 298 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => _u 299 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => _u 300 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => _u 301 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => _u 302 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => _u 303 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => _u 304 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => _u 305 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => _u 306 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => _u 307 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => _u 308 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => _u 309 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => _u 310 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => _u 311 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => _u 312 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => _u 313 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => _u 314 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => _u 315 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => _u 316 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => _u 31 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => _u 317 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => _u 33 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => _u 318 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => _u 35 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => _u 37 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => _u 319 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => _u 39 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => _u 320 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => _u 43 p.h18 a47 a52.2.2.2.1))
          (fun a51 => _u 321 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => _u 42 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => _u 322 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => _u 323 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 324 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => _u 325 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 bad))
      (fun a47 => _u 326 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => _u 327 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (uAPn q)
      (fun a47 => _u 328 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (uj8 gg)
       (fun a48 => Or.elim (uAPj d)
        (fun a49 => _u 329 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => _u 330 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => _u 331 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 332 p.h0 p.h2 p.h8 p.h9 p.h11 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 bad)
       (fun a48 => _u 333 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (uACF q)
       (fun a48 => Or.elim (uoF z)
        (fun a49 => _u 334 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => _u 235 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => _u 335 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => _u 336 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut4 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkD
private theorem uBkE {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => _u 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => _u 337 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => _u 338 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => _u 339 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => _u 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => _u 0 p.h15 p.h17 p.h25 a51)
     (fun a51 => _u 340 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 .exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => _u 7 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => _u 341 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => _u 342 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => _u 343 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => _u 344 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => _u 345 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => Or.elim (udm d)
          (fun a47 => _u 248 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a44 a45 a46 a47)
          (fun a47 => _u 346 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a41 a42 a43 a47 bad))
         (fun a46 => _u 347 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => _u 348 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => _u 349 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => _u 350 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => _u 351 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => _u 352 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => _u 353 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => _u 354 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => _u 355 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a41 a42 a44 a46 bad)))))
     (fun a42 => _u 356 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => _u 357 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => _u 358 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 .exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => _u 359 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => _u 360 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => _u 361 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => _u 362 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => _u 363 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => _u 364 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => _u 365 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad)
          (fun a51 => _u 366 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => _u 31 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => _u 367 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 p.h31 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 a50 bad)
         (fun a50 => _u 368 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => _u 33 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => _u 369 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => _u 35 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => _u 36 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => _u 37 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => _u 370 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => _u 39 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => _u 371 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => _u 43 p.h18 a47 a52.2.2.2.1))
          (fun a51 => _u 372 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => _u 42 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => _u 373 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => _u 374 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => _u 375 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uBOE d)
        (fun a49 => _u 376 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (uAmP tt)
         (fun a50 => _u 277 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => _u 377 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => _u 378 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => _u 379 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (uAPn q)
      (fun a47 => _u 380 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (uj8 gg)
       (fun a48 => Or.elim (uAPj d)
        (fun a49 => _u 381 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => _u 382 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => _u 383 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => Or.elim (uAPn q)
        (fun a49 => _u 384 p.h0 p.h2 p.h3 p.h9 p.h11 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a49 bad)
        (fun a49 => _u 385 p.h2 p.h3 p.h4 p.h8 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 a49 bad))
       (fun a48 => _u 386 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (uACF q)
       (fun a48 => Or.elim (uoF z)
        (fun a49 => _u 387 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => _u 235 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => _u 388 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => _u 389 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkE
private theorem uBkF {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullFlat74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 <= 100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*aa:=by
 let _u:=ub4 i b v k r e w a c j G f t q aa gg ff d tt u z
 by_contra! bad
 rcases p.br with zz|ll|hh
 .exact Or.elim p.vt
   (fun a44 => Or.elim (udm q)
    (fun a45 => Or.elim (uit gg)
     (fun a46 => _u 0 p.h15 p.h17 p.h25 a46)
     (fun a46 => Or.elim (uit aa)
      (fun a47 => _u 390 p.h9 p.h19 a47)
      (fun a47 => Or.elim (udm u)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm d)
         (fun a50 => Or.elim (udm i)
          (fun a51 => Or.elim (uit q)
           (fun a52 => _u 391 p.h5 p.h8 p.h9 p.h21 p.h23 p.h29 p.h31 zz.1.2.2.2.2.2.1 a48 a49 a50 a52)
           (fun a52 => _u 392 p.h2 p.h10 p.h15 p.h20 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a44 a46 a47 a48 a49 a50 a51 a52 bad))
          (fun a51 => Or.elim (udm w)
           (fun a52 => _u 393 p.h2 p.h5 p.h15 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a46 a47 a48 a49 a50 a51 a52 bad)
           (fun a52 => _u 394 p.h3 p.h11 p.h15 p.h21 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a45 a46 a47 a48 a49 a50 a51 a52 bad)))
         (fun a50 => Or.elim (uit q)
          (fun a51 => _u 395 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a51 bad)
          (fun a51 => Or.elim (uit ff)
           (fun a52 => _u 54 p.h12 p.h23 zz.1.2.2.2.2.2.1 a52)
           (fun a52 => Or.elim (udm tt)
            (fun a53 => _u 396 p.h28 p.h33 a50 a53)
            (fun a53 => _u 397 p.h2 p.h4 p.h7 p.h14 p.h15 p.h19 p.h20 p.h22 p.h24 p.h32 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a51 a52 a53 bad)))))
        (fun a49 => Or.elim (uit q)
         (fun a50 => _u 395 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a50 bad)
         (fun a50 => Or.elim (udm aa)
          (fun a51 => _u 398 p.h2 p.h4 p.h7 p.h13 p.h15 p.h19 p.h20 p.h22 p.h24 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a49 a50 a51 bad)
          (fun a51 => _u 399 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h15 p.h19 p.h21 p.h22 p.h24 p.h35 zz.1.2.2.2.1 a45 a46 a49 a51 bad))))
       (fun a48 => Or.elim (uit q)
        (fun a49 => _u 400 p.h2 p.h4 p.h5 p.h7 p.h15 p.h19 p.h21 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => _u 401 p.h2 p.h4 p.h6 p.h7 p.h13 p.h14 p.h15 p.h19 p.h20 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a48 a49 bad)))))
    (fun a45 => _u 402 p.h2 p.h4 p.h6 p.h7 p.h15 p.h17 p.h19 p.h20 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim zz.2.2.1
    (fun a50 => _u 5 a44.1 a50)
    (fun a50 => Or.elim (uit gg)
     (fun a53 => _u 0 p.h15 p.h17 p.h25 a53)
     (fun a53 => Or.elim (udm tt)
      (fun a54 => Or.elim (uit u)
       (fun a55 => _u 403 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h31 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a55 bad)
       (fun a55 => Or.elim zz.2.2.2
        (fun a56 => _u 5 a44.1 a56)
        (fun yz => Or.elim yz (fun a56 => _u 404 p.h30 a44.2.2.2.1 a50.2.1 a55 a56) (fun a56 => _u 405 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.2.1 a50.2.1 a53 a55 a56 bad))))
      (fun a54 => _u 406 p.h0 p.h2 p.h7 p.h14 p.h15 p.h19 p.h24 p.h32 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a54 bad))))
 .exact _u 407 p.h0 p.h2 p.h4 p.h6 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 ll.1 ll.2.2.1 ll.2.2.2.2 bad
 .exact _u 408 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 hh.1 hh.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 bad
theorem PointEven74.cut6 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0 /\ (r-f)%4=0 /\ t=a%2):
 0 <= 100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*(a/2):=by
 have pp:=p.uCN5 h
 clear p h
 revert pp
 apply uBkF
end ProximityPrize.SubmissionBinaryLower.T60
section
set_option maxHeartbeats 130000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
private def epEzArrp0 : V64 (FQ.R) := ⟨⟨⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.sub (.v 0) (.v 1))),(.le (.k 0) (.v 4)),(.le (.k 0) (.sub (.add (.add (.mul 6 (.v 0)) (.mul 4 (.v 3))) (.v 4)) (.mul 2 (.v 6))))⟩,⟨(.le (.k 0) (.v 8)),(.le (.k 0) (.add (.v 0) (.v 11))),(.le (.k 0) (.v 12)),(.le (.k 0) (.neg (.v 10)))⟩,⟨(.le (.k 0) (.v 9)),(.le (.k 0) (.neg (.v 2))),(.le (.k 0) (.neg (.v 5))),(.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)))⟩,⟨(.le (.k 0) (.neg (.v 13))),(.lt (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 69018393 (.v 1))) (.mul 44923180 (.v 2))) (.mul 12344199 (.v 3))) (.mul 10117405 (.v 4))) (.mul 20912516 (.v 5))) (.mul 8568324 (.v 6))) (.mul 6701436 (.v 8))) (.mul 20912519 (.v 9))) (.mul 8519910 (.v 10))) (.mul 8519916 (.v 11))) (.mul 8519918 (.v 12))) (.mul 10068987 (.v 13))) (.k 0)),(.le (.k 0) (.add (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 11))) (.k 1))),(.le (.k 0) (.sub (.v 7) (.mul 2 (.v 13))))⟩⟩,⟨⟨(.le (.k 0) (.neg (.v 0))),(.le (.k 0) (.sub (.v 13) (.k 1))),(.le (.k 0) (.sub (.v 5) (.v 11))),(.le (.k 0) (.sub (.add (.sub (.sub (.mul 3 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 6)))⟩,⟨(.le (.k 0) (.sub (.v 4) (.v 11))),(.le (.k 0) (.add (.add (.add (.sub (.sub (.v 6) (.v 7)) (.v 10)) (.v 11)) (.v 12)) (.k 1))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 2))),(.le (.k 0) (.sub (.add (.v 0) (.v 4)) (.v 6)))⟩,⟨(.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.k 16))),(.le (.k 0) (.add (.neg (.v 5)) (.k 1))),(.le (.k 0) (.sub (.sub (.v 5) (.v 11)) (.k 2))),(.le (.k 0) (.add (.v 0) (.v 3)))⟩,⟨(.le (.k 0) (.add (.neg (.v 5)) (.v 11))),(.le (.k 0) (.sub (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.k 16))),(.le (.k 0) (.sub (.sub (.v 4) (.v 6)) (.k 1))),(.le (.k 0) (.add (.sub (.v 3) (.v 4)) (.v 6)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 4)) (.v 11))),(.le (.k 0) (.add (.sub (.mul 2 (.v 0)) (.mul 2 (.v 6))) (.v 7))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 2))),(.le (.k 0) (.sub (.v 12) (.k 2)))⟩,⟨(.le (.k 0) (.sub (.v 0) (.k 1))),(.le (.k 0) (.neg (.v 1))),(.le (.k 0) (.add (.neg (.v 1)) (.k 1))),(.le (.k 0) (.add (.neg (.v 2)) (.k 1)))⟩,⟨(.le (.k 0) (.sub (.v 4) (.k 2))),(.le (.k 0) (.neg (.v 6))),(.le (.k 0) (.add (.neg (.v 7)) (.k 1))),(.le (.k 0) (.v 7))⟩,⟨(.le (.k 0) (.sub (.v 10) (.k 32))),(.le (.k 0) (.add (.neg (.v 12)) (.k 30))),(.le (.k 0) (.v 2)),(.le (.k 0) (.add (.sub (.v 8) (.v 10)) (.k 32)))⟩⟩,⟨⟨(.le (.k 0) (.add (.neg (.v 5)) (.v 9))),(.le (.k 0) (.add (.neg (.v 12)) (.k 28))),(.le (.k 0) (.sub (.v 12) (.k 30))),(.le (.k 0) (.add (.neg (.v 6)) (.k 1)))⟩,⟨(.le (.k 0) (.sub (.v 6) (.k 2))),(.le (.k 0) (.sub (.v 7) (.k 1))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 20))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 22)))⟩,⟨(.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.v 11)) (.mul 2 (.v 12))) (.k 2))),(.le (.k 0) (.v 5)),(.le (.k 0) (.add (.neg (.v 12)) (.k 26))),(.le (.k 0) (.sub (.v 12) (.k 28)))⟩,⟨(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 4))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 6))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 6))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 8)))⟩⟩⟩
private def epEzArrp1 : V64 (FQ.R) := ⟨⟨⟨(.le (.k 0) (.sub (.v 12) (.k 32))),(.le (.k 0) (.add (.neg (.v 10)) (.k 32))),(.le (.k 0) (.sub (.v 10) (.k 64))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 14)))⟩,⟨(.le (.k 0) (.sub (.v 5) (.k 1))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 16))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 10))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 12)))⟩,⟨(.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.k 4))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 2))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 4))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 2)))⟩,⟨(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 4))),(.le (.k 0) (.sub (.v 4) (.k 1))),(.le (.k 0) (.sub (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 10)))),(.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 5 (.v 0)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 6))) (.mul 4 (.v 10))) (.k 2)))⟩⟩,⟨⟨(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 18))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 16))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 14))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 12)))⟩,⟨(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 8))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 10))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 10))),(.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.k 32)))⟩,⟨(.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.v 6))),(.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.k 48))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 14))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 16)))⟩,⟨(.le (.k 0) (.add (.neg (.v 12)) (.k 6))),(.le (.k 0) (.sub (.v 12) (.k 8))),(.le (.k 0) (.add (.add (.neg (.v 7)) (.mul 2 (.v 13))) (.k 1))),(.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 10))))⟩⟩,⟨⟨(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 18))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 20))),(.le (.k 0) (.add (.neg (.v 12)) (.k 8))),(.le (.k 0) (.sub (.v 12) (.k 10)))⟩,⟨(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 24))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 26))),(.le (.k 0) (.neg (.v 7))),(.le (.k 0) (.sub (.add (.sub (.neg (.v 0)) (.v 4)) (.v 6)) (.k 1)))⟩,⟨(.le (.k 0) (.add (.neg (.v 13)) (.k 2))),(.le (.k 0) (.sub (.v 13) (.k 3))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 8))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 12)))⟩,⟨(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 14))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 10))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 4))),(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 16)))⟩⟩,⟨⟨(.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.k 18))),(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 20))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 6))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 12)))⟩,⟨(.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.k 48))),(.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.k 64))),(.le (.k 0) (.add (.neg (.v 13)) (.k 1))),(.le (.k 0) (.sub (.v 13) (.k 2)))⟩,⟨(.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.k 18))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 6))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 22))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 24)))⟩,⟨(.le (.k 0) (.add (.neg (.v 0)) (.k 1))),(.le (.k 0) (.add (.neg (.v 13)) (.k 3))),(.le (.k 0) (.sub (.v 13) (.k 4))),(.le (.k 0) (.sub (.v 2) (.k 1)))⟩⟩⟩
private def epEzArrp2 : V64 (FQ.R) := ⟨⟨⟨(.lt (.sub (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 88854999 (.v 1))) (.mul 25572708 (.v 2))) (.mul 7840745 (.v 3))) (.mul 5078427 (.v 4))) (.mul 12579181 (.v 5))) (.mul 4738443 (.v 6))) (.mul 5035925 (.v 8))) (.mul 19793090 (.v 9))) (.mul 5439642 (.v 10))) (.mul 5439648 (.v 11))) (.mul 5439650 (.v 12))) (.mul 5779622 (.v 13))) (.k 0)),(.le (.k 0) (.add (.neg (.v 8)) (.v 10))),(.le (.k 0) (.v 10)),(.le (.k 0) (.sub (.v 1) (.k 1)))⟩,⟨(.le (.k 0) (.neg (.v 12))),(.le (.k 0) (.add (.neg (.v 12)) (.k 24))),(.le (.k 0) (.sub (.v 12) (.k 26))),(.le (.k 0) (.add (.neg (.v 12)) (.k 10)))⟩,⟨(.le (.k 0) (.sub (.v 12) (.k 12))),(.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.k 16))),(.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.k 32))),(.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.k 26)))⟩,⟨(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 28))),(.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.k 8))),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩⟩,⟨⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩⟩,⟨⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩⟩,⟨⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩,⟨(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1)),(.le (.k 0) (.v 1))⟩⟩⟩
private def epEzArr : V256 (FQ.R) := ⟨epEzArrp0,epEzArrp1,epEzArrp2,epEzArrp0⟩
private def epEzCp0 : V64 Nat := ⟨⟨⟨_hT,0x22186614801c44252242214201e1c6,0x196634520400d408472305694b410638e48ca4a09cd21a2c161412100e1e2a0c2808260200f,0x288c2040042414e392334c5a07508d29233035a09ce21a3014122e100e1e0c1c2808040200f⟩,⟨0x88c08c3403234200a324,0x100108820d6390d3169186630839c824a2b4a5209ce21a3a3812100e1e2a0c082632360200f,_hU,0x304c5829206714910e83485985688c28e1a820209ce21a443e38122042100e1e0c1c083202f⟩,⟨_hV,(_x2 _hU 109 0x801271187bc618e5088198660e5242120000000003 38 0xd89),_hW,(_x2 _hW 109 0x3c0a143f13b2d291586b40518fb19a8ff33c15a0c0000003 17 0x1)⟩,⟨0x758400d008441123308694b30aa39851c64a09ad21a185250144e100e0c0a08260200e,0x809c2402222541e3,0x2c40906298715038cd3101408240245a14202e582a569,0x3116724a324c59ad08040c73021108728561485ce21a621624181460582a5e26565c0200f⟩⟩,⟨⟨0x100109851946b076868106490811663922aca3a09ce21a666444241812602a0a0826560200f,0x2002130c328311033583b4b3925108724559485ce21a6864162418602a0a5e26565c0200f,0x31166248320d518b08043472821106724561475ce21a6a16245a181460582a5e265c0200f,_hX⟩,⟨0x100109851581a47234732c81167248698e5148411cd21a166e24181260582a0a5e26560200f,0x2002130832c810ac34e3a0b2923394234a30695ce21a306e2418122e70602a0a5e560200f,0xd4100108e41586188196834e494e59467270401e6c1bc204c41a7416181260582a285e2656720200f,0x40cd60ed18462cb38400d20844212514c728a4209ce21a66762c1812602a285e2656720200f⟩,⟨0x618402081887682110a2acc51ac2ce498e49485ce21a6876164018602a5e2656725c0200f,0x308c58a50d2100108e460eb392421a698e5148411cd21a6a162c181260582a285e26720200f,(_x0 _hX 94 0xb17),0x308c58ac0d2100108e46928196724a698e5148411cd21a16442c181260582a5e2656720200f⟩,⟨_hY,0x308c60a60d4100108e46928196824a69ce5949411cd21a167a181260582a285e2656720200f,(_x0 _hX 95 0x58b),0x308c58ac0d2100108e46928196724a698e5148411cd21a16447a181260582a5e2656720200f⟩⟩,⟨⟨(_x0 _hY 101 0x2b),0x308c60a60d4100108e46928196824a69ce5949411cd21a167e181260582a285e2656720200f,(_x0 _hY 101 0x29),0x80288108e8108494c31ca3565b03494669f6206c21a828018122e600a080672040200e⟩,⟨0x2002130c6b08196d1ce1a84212515272ca3391a184d21a848018122e602a0a5e2656720200f,0x308c60a50d4100108e468eb412439641cd3149411cd21a162c221260581e2a285e26720200f,0xc231859c548400423a8829c62465204686b50ced4bb60b88d41a302c122e7060581e2a1c5e720200f,0x6118c14c1ac200211c8d25033905a4929a7294a19cd21a16861260581e2a285e2656720200f⟩,⟨0x200211d4234358c23186a4b390538c490a4352ed82e1e11cd41a3086122e7060581e2a5e26720200f,0x188821c81865a4931ac31a1007382110a2aca5209ce21a24621660581e2a5e2656325c0200f,_hZ,0x63989148100330211c88152335472cb61455ac21a82186438168812602808260200e⟩,⟨(_x0 _hZ 61 0x2bea44f78bc18018c96489c1971bf47dca01eaf04000005407580274253f),0x328c60a40d2100108e458ab392339a418d2948411cd21a223816881260581e2a285e260200f,0xcc080084c19671523a8829c62445204686b50ced4bb60b88d41a3088122e7060581e2a1c0a5e0200f,(_x0 (_x0 (_x0 _hZ 280 0x1) 220 0x1) 102 0xea7)⟩⟩,⟨⟨0x200211d2234350cb3186a0b310438a48ca3b52ed82e1611cd41a308a88122e7060581e2a5e260200f,0x400b302a1d26b1049987143584d102488a3ac43b0c02ca86c41a4a8812482e7060581e2a1c5e2656f,0x304c10a34032403432044,_h00⟩,⟨0xcb052604b28a71d040ce212028c2343504c50ced4bb60b84d41a304c8812482e7060581e2a1c0a5ef,(_x0 (_x0 (_x0 _h00 214 0x1c403c078000c62bdd3ad7) 102 0x1f) 29 0x11),0xca318590530281ce408e192028a2343484b50ced4bb60b82d41a30384c8812482e7060581e2a1c5ef,(_x0 (_x0 (_x0 _h00 214 0x1c403c078000c62bdd3ad7) 103 0x19) 29 0x11)⟩,⟨0x140e711a1a4258ca318698b2102386484a2b52ed82e0611cd41a308c4c8812482e7060581e2a5e26f,(_x0 (_x0 (_x0 _h00 214 0x1c403c078000c62bdd3ad7) 101 0x65) 29 0x11),0x140e711a1a4258ca318698b2102386484a2b52ed82e0611cd41a308e4c8812482e7060581e2a5e26f,_h01⟩,⟨0x340400423885598d214598d21c5246519c7c10079d933a292c41a945a166a884e60581e2a5e260200f,(_x0 _h01 55 0x1a5647),0x6498c15a1a0200211c8b150a38a598919a428ea19cd21a442c166a884e60581e2a5e260200f,0x6518d1481a4200211c8c150b38c59c919a5290a19cd21a98166a884e60581e2a285e260200f⟩⟩⟩
private def epEzCp1 : V64 Nat := ⟨⟨⟨0x192630520400d0084722c5428d696538c48ca3a09cd21a642c1654884e601e2a285e260200f,0x4440c601844242346a201c325,0x538400ca0847220548c631a93145ace61445ac21a18823880169a884e6008260200e,0x6498c1481a0200211c8b150a38c5b4919a528ea19cd21a8438166a884e601e2a285e260200f⟩,⟨0x6498d14c428200211ce58c911cc28a22c34208ebc11c2b88d41a3818306a884e2e7060582a5e0200f,0x6518c1481a4200211c8d150b38c59c919a5290a19cd21a168a6a884e60581e2a285e260200f,0x68c6518c14e42c200211d0590e292211a51834a09ce21a308a54884e2e70601e2a0c5e0200f,_h02⟩,⟨(_x0 _h02 54 0x2cb3),(_x0 _h02 53 0x2e67),(_x0 _h02 55 0xb19),(_x0 _h02 53 0x4665)⟩,⟨(_x0 _h02 53 0x10020000000004463),_h03,_h04,(_x0 _h03 77 0x1)⟩⟩,⟨⟨_h05,_h06,_h07,0xc09a24022b8b6703⟩,⟨(_x0 _h05 54 0x40000000001e004000853504800000100000000000201812c2300bb),(_x0 _h06 53 0x3),(_x0 _h07 101 0x1),_h08⟩,⟨_h09,(_x0 (_x0 (_x0 _h05 249 0xe00400001) 172 0x7) 85 0x7c18035f),(_x0 _h06 54 0x1),(_x0 _h07 101 0x67)⟩,⟨0xc09a24022c4c2703,_h0a,(_x0 _h09 54 0x3b8033),(_x0 _h05 54 0x70040000300001e004000853524800000100000000069d0db31fa300bb)⟩⟩,⟨⟨(_x0 _h06 55 0x19),(_x2 _h07 221 0x100000000001 102 0x1983),0x1410c3082a8b68e70d2100411a624672ca338ba182d21a82cc18ca1220be70600a08267202f,0x390438610865a082a0813446684ae209cce26565c009⟩,⟨0x100350211c6434b30a930a6a0921cc28ce3fffc750c97c204c41a6a18ae129c7060580a5e26720200f,0x400d6084719cd20c59c55185352490a3391fff1d45a33a284c41a22ae129c7060581e1c5e26720200f,_h0b,(_x0 (_x0 (_x0 _h08 261 0x2803) 184 0x1c00001) 77 0x645718397b)⟩,⟨0x22186614801c4425296d214201e1c6,(_x0 (_x0 (_x0 _h05 249 0xe00400001) 172 0x7) 88 0x1a30061),0x2002130c1888396d1cac5cc33906a842125292a19cd21a84b09c70601e1c0a5e26725c0200f,(_x0 _h02 55 0x1e57)⟩,⟨(_x0 _h03 69 0x3939),(_x0 _h04 93 0x3939),(_x0 _h07 102 0x3882f4508a62ca0f5e23d269ca517db6f7b1b3134301e10600000000b),(_x0 _h05 88 0x6ef)⟩⟩,⟨⟨0x16d1841ac200211caa4d0838a630d3883248519621cd21a848e129eb09c70601e5e26720200f,(_x0 _h02 56 0xfab),(_x0 _h02 54 0x8010000000002da3),(_x0 _h03 69 0x3d25)⟩,⟨(_x0 _h04 93 0x3d25),(_x0 _h07 103 0x1c417a2845316507af11e934e528bedb7bd8d989a180f083000000005),0x400d6084718ad1845a8841c531869c92146611d13effcc12d41ab28a129eb09c70601e5e26720200f,0x184694c68a92ce100108eb0d820c851c6248521221ce21ae2129e9c7060581e0c5e26720200f⟩,⟨_h0c,(_x0 _h0c 54 0x2cb3),(_x0 _h0c 53 0x2e67),(_x0 _h0c 55 0xb19)⟩,⟨(_x0 _h0c 53 0x4665),(_x0 _h0c 58 0x23b),(_x0 _h0c 55 0x1e57),(_x0 _h0c 54 0x801000000000302d)⟩⟩⟩
private def epEzCp2 : V64 Nat := ⟨⟨⟨_h0d,(_x2 _h04 280 0x9 30 0x80301e0040080700000c0000000001c9ca28b8b3b041f901b),(_x0 _h0d 79 0xf),_h0e⟩,⟨_h0f,0x200c331a188558211d25a8841c534e49046146611ce21aaab2a69eb09c70601e5e325c0200f,0x328c68ab0801a4108e460ab410738869891945611cd21a8eb2e688129e9c70601e5e260200f,(_x0 _h0f 101 0x1)⟩,⟨_h0g,_h0h,(_x0 (_x0 (_x0 _h0g 271 0x3001) 172 0x7) 85 0x1f0365),(_x2 _h0h 106 0x1803 46 0x31f)⟩,⟨(_x0 _h0f 102 0x1),(_x0 _h0g 86 0x81),(_x0 _h0h 45 0x6a03),(_x0 (_x0 (_x0 _h0g 271 0x3001) 172 0x7) 87 0x1980d9)⟩⟩,⟨⟨(_x2 _h0h 106 0x1803 46 0x29f),(_x0 _h0f 101 0x3),(_x0 _h0g 85 0x3a73),(_x0 _h0h 46 0x3401)⟩,⟨(_x0 (_x0 (_x0 _h0g 271 0x3001) 172 0x7) 85 0x64035f),(_x2 _h0h 106 0x1803 46 0x21f),(_x0 _h0f 101 0x65),0x190628548402da08473105386488459ac28819d221ce21a82c6b22c6c88129e9c601e080200f⟩,⟨(_x0 _h0h 47 0x7d9),(_x0 (_x0 (_x0 _h0g 271 0x3001) 172 0x7) 86 0xa81af),(_x0 _h0d 46 0xe224070c018010060000000a8f2d3e2f31),(_x0 _h0e 106 0x163)⟩,⟨(_x2 _h0f 221 0x100000000001 103 0xcc1),_h0i,0x8031cc40a92d6084729a4244228e61430cc819ad21aec82b26e3888129e7060080200e,0x23180614809c4445224ee201e1c326⟩⟩,⟨⟨(_x0 (_x0 (_x0 _h0g 249 0xe00400001) 172 0x7) 88 0xae30061),0x16d0d432c200211ca94507388630d3082246515621cd21a843888129eb09c70601e5e260200f,(_x0 _h0c 56 0xfab),(_x0 _h0i 77 0xbe25a7b3520161e171f9c36895867e5b6074dd214000001d13150b51)⟩,⟨(_x0 _h0i 78 0xb4dd380d8a4234a30ce969174293f964f03a6e80a00c000e092c26a3),0x6a052130708ad2ca420c19c434e488a338db5b5b5da03a296c41aae4a8812489c7060581e1c5e2656f,_h0j,0x3502909838456965210710c19a7244519c6e475239903a296c41aae4c8812489c7060581e0a5e2656f⟩,⟨_h0k,_h0l,0x348280963845616d20e710c19a6244519c5e475239903a294c41a84e84c8812489c70601e0a5e2656f,(_x0 (_x0 (_x0 _h0k 202 0x1a529a690d78cd09200030007) 103 0x1a0b) 29 0x2301)⟩,⟨_h0m,_h0n,(_x0 _h0m 102 0x2d),(_x0 _h0n 54 0x3bb3)⟩⟩,⟨⟨(_x0 _h0m 101 0x2b),(_x0 _h0n 53 0x7567),0x6098d0c02b0148e72d0418e19a524422ca204a611ce21aa8a4b24c489eb09c70601e5e325cf,0x690503984604b19459c829c231a69090943678a52300611cd41aa6b24c8812489eb09c70601e5e26f⟩,⟨0x324c60ad0d0128138e4582b310538469090943611cd21ab48cb24c8812489e9c70601e5e26f,_h0o,_h0p,(_x0 _h0o 94 0x1d81)⟩,⟨(_x0 _h0p 101 0x1),(_x0 _h0o 93 0x3a73),(_x0 _h0p 101 0x67),_h0q⟩,⟨(_x0 _h0n 55 0x1653),0x6398b15468c901cc2025b472089284198128485ce21a82fa2c6eb24c881248be7060bc08f,(_x0 _h0p 101 0x2b),(_x2 _h0o 217 0x2e217320edc3512f68225 93 0x10001800002545)⟩⟩⟩
private def epEzCp3 : V64 Nat := ⟨⟨⟨(_x0 _h0n 55 0x1dd3),(_x2 _h0o 271 0x3807 96 0xcc1),0x320c59a42da484e61021ca228130490c050d033a0802dec8ed41a84fcf4e84c8812489c70601e5e26f,(_x0 _h0q 103 0x13)⟩,⟨(_x0 _h0p 101 0x7e87b8040ea5a41dbdc79ed3d4a2ef6ccf3366268603c20c00000004d),(_x0 _h0j 101 0x2c03),0x100340211c4428b20a719262cd312339a515ffe3a864c819cd41a18ae386a884e9c7060585e260200f,0x850400d05b4108e539ae18c931669491144118a19cd21a82b2385488feb0be70601e080200f⟩,⟨0x3008216730a29870823447284c8d66a209e9c328,0x424e18c83142b0d29222da3984584028819c10a09ce21a82cab23854884ebe70601e080200f,_h0r,(_x0 _h0i 78 0x801a410eb39eb0358428c385abcc6f7138b81dd5ad8cbb028180190a148017)⟩,⟨(_x0 _h0r 101 0xd21000ac6783d4acbbdb6b9b120b60af1c6f1cafffce08003001b5f),0xa22460a0c21a52cc204759cc19451c348405ad3001816141220100e0c0a08043602e,0xa4e690730a290350401c8c0d222c6698a40cb411cd3002216141220101e2a1c2902082602f,0x15182206690b38e538c4845488d198520358405ce300301412202e100e1e2a0c1c0a0802f⟩⟩,⟨⟨0x150810d6100719a52d0308c610638e490569495ce3003a381220100e1e2a0c0826323602f,(_xR _hU 7 0 0x1ddac474be444c6a342e02165810226604f),0x6098b05240ce28e8244690b30ad11851c350405ce300443e38122042100e1e0c1c083202f,(_x2 _hV 192 0x3cc614438611d061cf5 117 0x8d)⟩,⟨(_x2 _hU 109 0x1876a08ab2795abe0ab5a4623bf77098b5772864e0008d03 38 0xd89),(_x0 _hW 117 0x184308000000000008d),0x4430cc210140423414f81c565,0x5006704c124722c3488d1964190628e6145411ac3001816384c141248100e0c082604e⟩,⟨0x8e588e4904354318c58e304a2b04406042c240250822170614f81e2b04265cd,0x6518c05040873869096200e212134659456946611ce30044384c14124842100e1e0c1c0826f,0x328c68a20d20a0258e4602d1966208714909475cd3002c164c141248100e1e2a0c280826f,0x2803482809639181b06410e29222cc6b4a38ca411cd30046164c141248100e1e1c28082604f⟩,⟨0x6518c050404d11651c6710900a711a5183484b5ce30030384c1412482e100e1e2a0c1c08f,0x758270d010040922306690b28aa398324a3209ad300185250144e20100e0c0a082602e,_h0s,0xa4c20ad0d410072305404e316724669465948411cd300f21624122060581e2a0a5e265602f⟩⟩,⟨⟨0x30967354408149851cc10041924196730569485ce3003a18245a2060582a0a0826565c02f,0x121048608631a83925a8538eb11850c328405ad3003e6682186444241220600a0802e,0x611d809820082246610638a8352728b59455ad30068821864162420600a08265c02e,0x309a92040a0c296d1cc100419241942ace61475ce300841816245a20602a0a5e26565c02f⟩,⟨0x22186610801c54252222414201e1c6,0x15182206598541c52423307488d28e1ac20208ebac182b88d500302412202e7060581e2a1c0a5e02f,(_x0 _h0s 69 0x300000800000000004000000277a3119),_h0t⟩,⟨(_x0 _h0s 69 0x3000008000000000040000004e0d8e19),(_x2 _h0t 219 0xe000000000007 93 0x68471d),(_x2 _h0t 246 0xe82984b843801 45 0x80f00000c008000000077001f19201c231a01),0x1006118c14a1a8108e458eb41ad20c71c921495cd3010c98161260581e2a285e26720200f⟩,⟨0x52204611030d41007216724a698e60ad290ba096d5003a1876122060582a5e2656723602f,0x819aa1d8308c496624872c5288d08051c340215ce3003e6618762c12602a285e56720200f,0x30903184624d58ed2cc0a02008424a2a8e61475ce300681876162c20602a5e2656725c02f,0x304c50a40501a4200e458ab312321a694e6147411cd3006a18162c122060582a285e267202f⟩⟩,⟨⟨0x304c58a40521a8200e460ab392339a418d2948411cd30022162c122060581e2a285e267202f,(_x2 _h0t 246 0xe82984b843801 45 0x80f00000c008000000075001f19201c231a01),0x304c61661500a87490438a488469470d61010474dd06cb06d500302c12202e7060581e2a1c5e7202f,0x304c60a50541ac200e468e811c72d0490d3149411cd300168a122060581e2a285e26567202f⟩,⟨0x543a44686b080304c61a82cc410e292328e9ba0d960a09cd500308a12202e7060581e2a5e267202f,0xa105039c418c2248614d51cb2d851834840611ad30082188012202e600a0806720402e,0xa4c29ab2da4087306a08020c60924150730a3a09ce30084188012202e602a0a5e26567202f,0xa86098d1483a43584010459cd610538c48ca4209ce3002c8012202e60581e2a285e267202f⟩,⟨0x32cc60a40521a8200e468a809c62ce48cd2948411cd300163888122060581e2a285e265602f,0x32cc616514e0a474103388484469460d41010474dd06cb04d50030388812202e7060581e2a1c5e02f,0x32cc60a40521a8200e468a809c62ce48cd2948411cd300168a88122060581e2a285e265602f,0x523a04686a08032cc61a72ca40ce212228c9ba0d960609cd500308a8812202e7060581e2a5e2602f⟩,⟨0x801660543a4d62091ac2688138a48866147588747fa5cb06c5004a8812482e7060581e2a1c5e2656f,0x28035029098391a2a02718b3923196520d638ba188c300164c88124860581e2a285e265604f,0x200594148e835871dc424232c469460d41310474dd08ab04c500304c8812482e7060581e2a1c5e56f,0xa056069080391a1a16714b312219451cd6389a186c300169a6a884e2060581e2a285e2602f⟩⟩⟩
private def epEzCp4 : V64 Nat := ⟨⟨⟨0x641632420988498d158394d108a396510338405ce300246c18306a884e202e60582a5e02f,_h0u,0x2518e628559a3242390441c92d8508330405ad300826e381830884e202e70600802e,0x9c7310a2da6b0a38d01004092219272ca2286747fa5cb18c5008438186a884e202e70602a5e2602f⟩,⟨(_x0 _h0u 109 0x51),0x328c60a30501a4200e4686859c52cc488d2147411cd300168a6a884e2060581e2a285e2602f,0xd10ca3182981410b1ce58ce212111a514348405ce300308a54884e202e70601e2a0c5e02f,0x1510238a630d41661d223420063248304a3a0677d7926b16d500ae6c12209c7060581e5e26567202f⟩,⟨0x1496c1821a872a0f634d290638648845944080a19cd300a282b212209eb09c70601e087202f,(_x0 (_x0 (_x0 _h08 262 0x803) 185 0xc00001) 77 0x8d0021152115),0xc131a2b01416b1ce418e19a5244228a2069080819ce3007ac082b212209e9c70601e087202f,(_x2 _h0a 195 0x38670000003 80 0x11a000040307)⟩,⟨0xc131a2a41396b1cc414e1922358228a2068080819ce30098c682b26c12209e9c601e087202f,_h0v,(_x0 _h03 69 0x80080000000c0000001c042f),0x1006118d1561a8108e460eb310938a6a0921475cd30098ae6e129c7060581e5e26720200f⟩⟩,⟨⟨(_x2 _h0b 239 0xe93564a486167 117 0x8d),(_x0 (_x0 (_x0 _h08 261 0x2803) 184 0x1c00001) 77 0x8d645718397b),0x22186610801c54252d29614201e1c6,(_x0 _h06 45 0x300600000000000192f)⟩,⟨0xc13182a81416d1ce418e19a524422ca2069080819ce3008298b26e12209e9c70601e087202f,(_x0 _h0v 103 0x13),(_x0 _h03 70 0x400000000004000000229b81),0xc09a240230ef6703⟩,⟨0x308c60ab0801a4108e450eb310838a490d69475cd301102cc8ae129c60581e0826720200f,0x394440610865908320813c46712209cce5826565c009,0x1398315469460922396430b48e611a510340405ce30114cc18ca821220be70600a087202f,0x201082c6318c50a91c80944386144a225166aae14209c58265c00b⟩,⟨0x7308296a184634558e80801a41088334e490a3209ce3002c18ca8212be7060bc0826720200f,0x730828292d6610568e80d4100411a718248ca3209ce3011818821220be7060bc0a08267202f,0x1006118d1581a8108e458eb310938a6a0921475cd3002ccaae129c7060581e0826720200f,0x14983208714559a7182488b60e811a518350405ce300b282f61220be70601e1c0a087202f⟩⟩,⟨⟨0x58614830612da3956a88020ce39a9184490a4209cd3008420b09c70601e1c0a5e26725c02f,_h0w,0x525906598c15a3a0839c334c1a820081244515221ce3011a868812209e9c7060581e5e2602f,(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025124d195f)⟩,⟨_h0x,(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025174d195f),(_x0 _h0x 101 0x5),(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025164d195f)⟩,⟨(_x0 _h0x 103 0x1),(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025154d195f),0x6502931a184558e72d0418e19a5244230a2040611ce3007cb2a288209eb09c70601e5e5c02f,0x281946345586908039181ace694831c3244511621cd3007eb2b68812209e9c70601e5e2602f⟩,⟨(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025144d195f),_h0y,(_x0 (_x0 (_x0 _h0y 270 0x3001) 182 0x7) 87 0x190e4b),(_x0 _h0x 102 0x1486a08830ac45680174902400b592281e3ae68ca524803e781800d83)⟩⟩,⟨⟨(_x0 _h0w 77 0xa4808c534c308d480d5b8f21bc26d03a719811f8ed024c4030025724d195f),(_x0 _h0y 86 0xad),(_x0 (_x0 (_x0 _h0y 270 0x3001) 182 0x7) 85 0x15392d),(_x0 _h0x 106 0x1486a08830ac45680174902400b592281e3ae68ca524803e781800db)⟩,⟨(_x0 _h0w 77 0xa4808c534e308d480d5baf21bc26d03a719811f8ed024c4030016134d195f),(_x0 _h0i 117 0xcab1503878ab9d62bd6a1a9fd68a3de46a2dd3360008d),(_x0 _h0y 89 0x575),(_x0 _h0x 102 0x1486a08830ac45680174902400b592281e3ae68ca524803e781800d99)⟩,⟨0x6498a04e408e18ac34a484b68e6116510340405ce30082cab238881220be70601e1c0802f,0x2021a4b68e711810440b88328c59a6246515745780910c50084e8388812209c70601e5e265602f,(_xR _h0x 1 3 0x27062d74077f0166dd983661a3a490a022e26afa07),0x5660c820602cc3954989a204e29a8244330a3a09cd3004a8848b09c7060581e1c0a5e265cf⟩,⟨_h0z,(_x0 _h0z 77 0x8ef),0xd20a0258e1158590839c3194634d312228abac9d2ea80d5002cae4c8812489c7060581e5e2656f,0x324c60ad0d009c250e4582b1906384694909445cd300ca38ae4c8812489c7060581e5e26f⟩⟩⟩
private def epEzCp5 : V64 Nat := ⟨⟨⟨0x141820d22b4258e46028196734c710908ca28aa19cd30118ae4c8812489c70601e1c0a5e26f,(_x0 _h0k 117 0x8d),(_x0 _h0l 117 0x9c5c50b3a5ad2624090dbabdf1f58826d9864f5e7188d),(_x0 _h0h 39 0xc01800000000000c121b)⟩,⟨(_x0 _h0l 102 0x4e2e2859d2d693120486dd5ef8fac4136cc327af38c46800f),0x5460c820602da39528898204e29a724432ca3209cd300844c8848b09c70601e1c0a5e265cf,0x6096431a2b0300291d041ce19a624422ca284a5ce300246cb24c48b09c7060581e5e325cf,(_x0 _h0m 117 0x7db364e40bb6e3e999cd4fcd3a6da0b06db8b19180008d)⟩,⟨(_x0 _h0h 39 0x7d91b),(_x0 _h0m 102 0x3ed9b27205db71f4cce6a7e69d36d05836dc58c8c00046802d),_h0A,(_x2 _h0q 117 0x7d1e9d4b4b52b4ce2d0628ffb1955144f3f65b1080008d 49 0x1)⟩,⟨(_x0 _h0A 103 0x13),(_xR _h0q 7 1 0xeed625bf97261940881361786406f10187),(_x0 _h0A 102 0x29),(_xR _h0q 7 1 0xeed625be77261940881361786406f10187)⟩⟩,⟨⟨0xd25b4650281ca7344b100414e118c348484a1a09cd30084384c8812489eb09c70601e5e26f,0xd058c850e61181042099262cd292239a51174578090ec50018ae386a884e209c7060585e2602f,0x100e61030d05b4108e539a6498a34a48845944411cd3008218b23888feb0be7060bc080200f,0x3008216730c2947082344728424c86a209e9c328⟩,⟨0x100e59030d05b4108e539a6498c34a48845144411cd300822c18b288feb0be7060bc080200f,0x3008216730c2947082344728496f46a209e9c328,0x3048482731a2b0340e62ca6909108a39650c20209ce300786c18b26afe20b09c70605e3202f,_h0B⟩,⟨0x42820068192630568211ce598411a524672ca2209ce300c27a186a884eb09c70605e260200f,0x2006719062c560211c8d15092cc694919ca288a19cd300e86e98186a884e9c70605e260200f,(_x2 _h0B 196 0x80000c00000007 93 0x257655),0x6418b158694911ca2065b473089080510338215ce30082f62c18b2884ebe7060bc080200f⟩,⟨0x1318a348424b68e511810030922396320a1a0677d7926b0ed50084e818c86a884e209c70605e2602f,(_x2 _h0B 230 0xc00003 93 0x25003d),0x849c3190628561a52445b47308b080510338215ce30082cab23854884ebe70601e080200f,0x2141a0b68e611810420b86324c59a524451174578090ec50084e8386a884e209c70601e5e2602f⟩⟩,⟨⟨(_x0 _h0r 109 0x8042c35269446894e288d1b89e940c3bebe2395a5696168c038d37),_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩⟩,⟨⟨_hT,_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩,⟨_hT,_hT,_hT,_hT⟩⟩⟩
private theorem epEzOk : epCheckNEL epEzArr epEzCp0 [epEzCp1,epEzCp2,epEzCp3,epEzCp4,epEzCp5] = true := rfl
private theorem ezUse (i b v k r e w a c j G f t u:ℤ) (idx:Nat):
 FQ.ApplyRows [i,b,v,k,r,e,w,a,c,j,G,f,t,u] (epDecRows epEzArr (epGetC epEzCp0 [epEzCp1,epEzCp2,epEzCp3,epEzCp4,epEzCp5] idx)) :=
 FQ.curryRows _ _ (fun hs => epRefute _ epEzArr epEzCp0 [epEzCp1,epEzCp2,epEzCp3,epEzCp4,epEzCp5] epEzOk idx hs)
theorem PointEven74.ez0 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-69018393*b-44923180*v+12344199*k+10117405*r-20912516*e-8568324*w+6701436*c+20912519*j-8519910*G+8519916*f+8519918*t-10068987*(a/2):=by
 let u:=a/2
 let _e:=ezUse i b v k r e w a c j G f t u
 by_contra! bad
 obtain ⟨base,three,ords,fst,br⟩:=p
 have ezS0:(0 <= -k+r-w) \/ (0 <= k-r+w-16):=by clear * - ords fst h u;omega
 have ezS1:(0 <= -u) \/ (0 <= u-1):=by clear * - ords fst h u;omega
 have ezS2:(0 <= e-f) \/ (0 <= -e+f-2):=by clear * - ords fst h u;omega
 have ezS3:(0 <= e-f-2) \/ (0 <= -e+f):=by clear * - ords fst h u;omega
 have ezS4:(0 <= -k+r-w-16) \/ (0 <= k-r+w):=by clear * - ords fst h u;omega
 have ezS5:(0 <= -t) \/ (0 <= t-2):=by clear * - ords fst h u;omega
 have ezS6:(0 <= -r+f) \/ (0 <= r-f-2):=by clear * - ords fst h u;omega
 have ezS7:(0 <= e-f+12) \/ (0 <= -e+f-14):=by clear * - ords fst h u;omega
 have ezS8:(0 <= -t+30) \/ (0 <= t-32):=by clear * - ords fst h u;omega
 have ezS9:(0 <= -r+f+20) \/ (0 <= r-f-22):=by clear * - ords fst h u;omega
 have ezS10:(0 <= -t+28) \/ (0 <= t-30):=by clear * - ords fst h u;omega
 have ezS11:(0 <= -a) \/ (0 <= a-1):=by clear * - ords fst h u;omega
 have ezS12:(0 <= -w+1) \/ (0 <= w-2):=by clear * - ords fst h u;omega
 have ezS13:(0 <= e-f+6) \/ (0 <= -e+f-8):=by clear * - ords fst h u;omega
 have ezS14:(0 <= e-f+4) \/ (0 <= -e+f-6):=by clear * - ords fst h u;omega
 have ezS15:(0 <= -t+26) \/ (0 <= t-28):=by clear * - ords fst h u;omega
 have ezS16:(0 <= -G+32) \/ (0 <= G-64):=by clear * - ords fst h u;omega
 have ezS17:(0 <= e-f+14) \/ (0 <= -e+f-16):=by clear * - ords fst h u;omega
 have ezS18:(0 <= e-f+10) \/ (0 <= -e+f-12):=by clear * - ords fst h u;omega
 have ezS19:(0 <= e-f+8) \/ (0 <= -e+f-10):=by clear * - ords fst h u;omega
 have ezS20:(0 <= -r+f+2) \/ (0 <= r-f-4):=by clear * - ords fst h u;omega
 have ezS21:(0 <= e-f+2) \/ (0 <= -e+f-4):=by clear * - ords fst h u;omega
 have ezS22:(0 <= e-f+18) \/ (0 <= -e+f-20):=by clear * - ords fst h u;omega
 have ezS23:(0 <= -r+f+18) \/ (0 <= r-f-20):=by clear * - ords fst h u;omega
 have ezS24:(0 <= -r+f+16) \/ (0 <= r-f-18):=by clear * - ords fst h u;omega
 have ezS25:(0 <= -r+f+14) \/ (0 <= r-f-16):=by clear * - ords fst h u;omega
 have ezS26:(0 <= -r+f+12) \/ (0 <= r-f-14):=by clear * - ords fst h u;omega
 have ezS27:(0 <= -r+f+10) \/ (0 <= r-f-12):=by clear * - ords fst h u;omega
 have ezS28:(0 <= -k+r-w+32) \/ (0 <= k-r+w-48):=by clear * - ords fst h u;omega
 have ezS29:(0 <= -t+6) \/ (0 <= t-8):=by clear * - ords fst h u;omega
 have ezS30:(0 <= -t+8) \/ (0 <= t-10):=by clear * - ords fst h u;omega
 have ezS31:(0 <= -r+f+24) \/ (0 <= r-f-26):=by clear * - ords fst h u;omega
 have ezS32:(0 <= -u+2) \/ (0 <= u-3):=by clear * - ords fst h u;omega
 have ezS33:(0 <= -r+f+8) \/ (0 <= r-f-10):=by clear * - ords fst h u;omega
 have ezS34:(0 <= -r+f+4) \/ (0 <= r-f-6):=by clear * - ords fst h u;omega
 have ezS35:(0 <= e-f+16) \/ (0 <= -e+f-18):=by clear * - ords fst h u;omega
 have ezS36:(0 <= -r+f+6) \/ (0 <= r-f-8):=by clear * - ords fst h u;omega
 have ezS37:(0 <= -k+r-w+48) \/ (0 <= k-r+w-64):=by clear * - ords fst h u;omega
 have ezS38:(0 <= -u+1) \/ (0 <= u-2):=by clear * - ords fst h u;omega
 have ezS39:(0 <= -r+f+22) \/ (0 <= r-f-24):=by clear * - ords fst h u;omega
 have ezS40:(0 <= -u+3) \/ (0 <= u-4):=by clear * - ords fst h u;omega
 have p0:0 <= i:=by clear * - base;omega
 have p1:0 <= b:=by clear * - base;omega
 have p2:0 <= i-b:=by clear * - base;omega
 have p3:0 <= v:=by clear * - base;omega
 have p4:0 <= -i-v+1:=by clear * - base;omega
 have p5:0 <= i+k:=by clear * - base;omega
 have p6:0 <= r:=by clear * - base;omega
 have p7:0 <= e:=by clear * - base;omega
 have p8:0 <= -e+1:=by clear * - base;omega
 have p9:0 <= a:=by clear * - base;omega
 have p10:0 <= 6*i+4*k+r-2*w:=by clear * - base;omega
 have p11:0 <= 3*i-b-4*v+2*k-w:=by clear * - base;omega
 have p12:0 <= G:=by clear * - ords;omega
 have p13:0 <= c:=by clear * - ords;omega
 have p14:0 <= -c+G:=by clear * - ords;omega
 have p15:0 <= c-G+32:=by clear * - ords;omega
 have p16:0 <= i+f:=by clear * - fst;omega
 have p17:0 <= r-f:=by clear * - fst;omega
 have p18:0 <= i-a+2*f+1:=by clear * - fst;omega
 have p19:0 <= t:=by clear * - h u;omega
 have p20:0 <= w-a-G+f+t+1:=by clear * - h u;omega
 have p21:0 <= a-2*u:=by clear * - h u;omega
 have p22:0 <= -a+2*u+1:=by clear * - h u;omega
 rcases br with hg|⟨hG,hj,hv,hh|hh⟩
 .have p23:0 <= G:=by clear * - hg h fst;omega
  have p23a:0 <= -G:=by clear * - hg h fst;omega
  have p24:0 <= j:=by clear * - hg h fst;omega
  have p24a:0 <= -j:=by clear * - hg h fst;omega
  have p25:0 <= 2*i-2*w+a:=by clear * - hg h fst;omega
  have p26:0 <= i+r-w:=by clear * - hg h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e /\ 0 <= -e):=by
   clear * - base hg
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS0 (fun d0x0 => Or.elim ezS1 (fun d1x0 => _e 0 p1 p2 p6 p10 p13 p16 p19 p23a p24 q1a q2a d0x0 d1x0 bad) (fun d1x0 => Or.elim ezS2 (fun d2x0 => _e 1 p18 p21 q0a q2a d1x0 d2x0) (fun d2x0 => _e 2 p1 p2 p11 p13 p17 p19 p20 p21 p23a p24 q1a q2a d0x0 d2x0 bad))) (fun d0x0 => _e 3 p1 p2 p6 p13 p17 p18 p19 p21 p23a p24 p26 q1a q2a d0x0 bad)
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e-1:=by clear * - cas three base hg;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hg;omega
   have q3:0 <= r-w-1:=by clear * - cas three base hg;omega
   have q4:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS3 (fun d0x0 => _e 4 p8 p16 q0a d0x0) (fun d0x0 => Or.elim ezS4 (fun d1x0 => _e 5 p1 p2 p5 p8 p11 p13 p19 p20 p21 p23a p24 q1a d0x0 d1x0 bad) (fun d1x0 => Or.elim ezS5 (fun d2x0 => Or.elim ezS2 (fun d3x0 => Or.elim ezS6 (fun d4x0 => _e 6 p1 p2 p8 p13 p19 p20 p21 p23a p24 q1a q3 d0x0 d1x0 d4x0 bad) (fun d4x0 => _e 7 p2 p8 p13 p18 p19 p21 p23a p24 p25 q0a q1a d0x0 d1x0 d4x0 bad)) (fun d3x0 => _e 8 p1 p2 p8 p11 p13 p17 p19 p20 p21 p23a p24 q1a q3 d3x0 bad)) (fun d2x0 => _e 9 p1 p2 p8 p13 p17 p18 p21 p23a p24 q1a q3 d0x0 d1x0 d2x0 bad)))
  .have q0:0 <= i-1:=by clear * - cas three base hg;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= b:=by clear * - cas three base hg;omega
   have q3a:0 <= -b:=by clear * - cas three base hg;omega
   have q4:0 <= k+w+1:=by clear * - cas three base hg;omega
   exact _e 10 p6 p10 p13 p17 p18 p19 p21 p23a p24 p26 q0 q1a q2a q3a bad
  .have q0:0 <= i-1:=by clear * - cas three base hg;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= b-1:=by clear * - cas three base hg;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hg;omega
   have q4:0 <= k+w+1:=by clear * - cas three base hg;omega
   exact _e 11 p6 p11 p13 p17 p18 p19 p21 p23a p24 p26 q0 q1a q2a q3a bad
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v-1:=by clear * - cas three base hg;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= a-1:=by clear * - cas three base hg;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hg;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hg;omega
   have q5:0 <= r-1:=by clear * - cas three base hg;omega
   have q6:0 <= r-2:=by clear * - cas three base hg;omega
   have q7:0 <= -w:=by clear * - cas three base hg;omega
   have q8:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS1 (fun d0x0 => _e 12 p1 p2 p11 p13 p16 p19 p23a p24 q1a q2a q6 q7 d0x0 bad) (fun d0x0 => _e 13 p21 q3a d0x0)
 .have p23:0 <= G-32:=by clear * - hG hj hv hh h fst;omega
  have p24:0 <= -e+j:=by clear * - hG hj hv hh h fst;omega
  have p24a:0 <= e-j:=by clear * - hG hj hv hh h fst;omega
  have p25:0 <= -i-v+e:=by clear * - hG hj hv hh h fst;omega
  have p26:0 <= -r+f+2*t+2:=by clear * - hG hj hv hh h fst;omega
  have p28:0 <= i+r-w:=by clear * - hG hj hv hh h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e-1 /\ 0 <= -e+1):=by
   clear * - base hG hj hv hh
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS7 (fun d0x0 => Or.elim ezS1 (fun d1x0 => Or.elim ezS8 (fun d2x0 => Or.elim ezS2 (fun d3x0 => Or.elim ezS6 (fun d4x0 => _e 14 p9 p20 p23 p28 q0a q2a d2x0 d3x0 d4x0) (fun d4x0 => Or.elim ezS9 (fun d5x0 => Or.elim ezS0 (fun d6x0 => Or.elim ezS10 (fun d7x0 => _e 15 p1 p2 p3 p9 p11 p15 p20 p23 p24 q2a d1x0 d3x0 d6x0 d7x0 bad) (fun d7x0 => Or.elim ezS11 (fun d8x0 => Or.elim ezS12 (fun d9x0 => _e 16 p1 p2 p9 p11 p13 p16 p20 p24 q1a d1x0 d3x0 d4x0 d7x0 d9x0 bad) (fun d9x0 => _e 17 p1 p2 p3 p9 p11 p15 p16 p20 p24 d1x0 d3x0 d6x0 d7x0 d9x0 bad)) (fun d8x0 => _e 18 p1 p2 p3 p11 p15 p20 p23 p24 q2a d1x0 d2x0 d3x0 d6x0 d8x0 bad))) (fun d6x0 => _e 19 p1 p2 p9 p15 p20 p23 p24 p28 q1a q2a d1x0 d3x0 d5x0 d6x0 bad)) (fun d5x0 => Or.elim ezS0 (fun d6x0 => _e 20 p1 p2 p9 p11 p15 p16 p20 p23 p24 q1a d1x0 d3x0 d5x0 d6x0 bad) (fun d6x0 => _e 21 p1 p2 p9 p15 p16 p20 p24 p26 p28 q1a d1x0 d3x0 d5x0 d6x0 bad)))) (fun d3x0 => Or.elim ezS13 (fun d4x0 => Or.elim ezS14 (fun d5x0 => Or.elim ezS6 (fun d6x0 => Or.elim ezS0 (fun d7x0 => Or.elim ezS15 (fun d8x0 => _e 22 p1 p2 p7 p9 p11 p15 p17 p20 p23 p24 q1a d1x0 d7x0 d8x0 bad) (fun d8x0 => Or.elim ezS11 (fun d9x0 => Or.elim ezS12 (fun d10x0 => _e 23 p1 p2 p7 p9 p11 p15 p17 p20 p24 q1a d1x0 d3x0 d8x0 d10x0 bad) (fun d10x0 => _e 24 p1 p2 p3 p7 p9 p11 p15 p20 p24 d1x0 d6x0 d7x0 d8x0 d10x0 bad)) (fun d9x0 => _e 25 p1 p2 p7 p11 p15 p17 p20 p23 p24 q1a d1x0 d3x0 d7x0 d9x0 bad))) (fun d7x0 => _e 26 p1 p2 p9 p15 p20 p23 p24 p28 q1a q2a d1x0 d5x0 d6x0 d7x0 bad)) (fun d6x0 => Or.elim ezS0 (fun d7x0 => _e 27 p1 p2 p7 p9 p11 p15 p20 p23 p24 q1a d1x0 d3x0 d6x0 d7x0 bad) (fun d7x0 => _e 28 p1 p2 p7 p9 p15 p20 p23 p24 p26 p28 q1a d1x0 d3x0 d7x0 bad))) (fun d5x0 => Or.elim ezS6 (fun d6x0 => Or.elim ezS0 (fun d7x0 => _e 29 p1 p2 p7 p9 p11 p15 p17 p20 p23 p24 q1a d1x0 d5x0 d7x0 bad) (fun d7x0 => _e 30 p1 p2 p9 p15 p20 p23 p24 p28 q1a q2a d1x0 d4x0 d6x0 d7x0 bad)) (fun d6x0 => Or.elim ezS0 (fun d7x0 => _e 31 p1 p2 p7 p9 p11 p15 p20 p23 p24 q1a d1x0 d5x0 d6x0 d7x0 bad) (fun d7x0 => _e 32 p1 p2 p7 p9 p15 p20 p23 p24 p26 p28 q1a d1x0 d5x0 d7x0 bad)))) (fun d4x0 => Or.elim ezS0 (fun d5x0 => _e 33 p1 p2 p7 p9 p11 p15 p17 p20 p23 p24 q1a d1x0 d4x0 d5x0 bad) (fun d5x0 => _e 34 p1 p2 p7 p9 p15 p20 p23 p24 p26 p28 q1a d1x0 d4x0 d5x0 bad)))) (fun d2x0 => Or.elim ezS16 (fun d3x0 => _e 35 p1 p2 p6 p7 p10 p13 p16 p24 p28 q1a d1x0 d2x0 d3x0 bad) (fun d3x0 => _e 36 p1 p2 p7 p9 p11 p15 p16 p20 p24 p28 q1a d1x0 d2x0 d3x0 bad))) (fun d1x0 => Or.elim ezS2 (fun d2x0 => _e 1 p18 p21 q0a q2a d1x0 d2x0) (fun d2x0 => Or.elim ezS0 (fun d3x0 => _e 37 p1 p2 p7 p11 p15 p17 p20 p21 p23 p24 q1a d1x0 d2x0 d3x0 bad) (fun d3x0 => _e 38 p1 p2 p7 p15 p18 p20 p21 p23 p24 p26 p28 q1a d2x0 d3x0 bad)))) (fun d0x0 => Or.elim ezS0 (fun d1x0 => _e 39 p1 p2 p7 p9 p11 p15 p17 p20 p21 p23 p24 q1a d0x0 d1x0 bad) (fun d1x0 => _e 40 p1 p2 p7 p11 p15 p20 p21 p23 p24 p26 p28 q1a d0x0 d1x0 bad))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS17 (fun d0x0 => Or.elim ezS0 (fun d1x0 => Or.elim ezS3 (fun d2x0 => _e 4 p8 p16 q0a d2x0) (fun d2x0 => Or.elim ezS10 (fun d3x0 => Or.elim ezS2 (fun d4x0 => _e 41 p1 p2 p3 p8 p9 p11 p15 p20 p21 p23 p24 d1x0 d3x0 d4x0 bad) (fun d4x0 => _e 42 p1 p2 p9 p11 p15 p17 p20 p21 p23 p24 q1a q2 d1x0 d4x0 bad)) (fun d3x0 => Or.elim ezS1 (fun d4x0 => Or.elim ezS16 (fun d5x0 => _e 43 p1 p2 p11 p13 p17 p24 q1a q2 d1x0 d2x0 d3x0 d4x0 d5x0 bad) (fun d5x0 => _e 44 p1 p2 p9 p11 p15 p17 p20 p24 q1a q2 d1x0 d2x0 d4x0 d5x0 bad)) (fun d4x0 => _e 45 p1 p2 p11 p15 p17 p20 p21 p23 p24 q1a q2 d1x0 d2x0 d4x0 bad)))) (fun d1x0 => _e 46 p1 p2 p15 p16 p18 p20 p21 p23 p24 p26 p28 q1a q2 d1x0 bad)) (fun d0x0 => Or.elim ezS0 (fun d1x0 => _e 47 p1 p2 p9 p11 p15 p17 p20 p21 p23 p24 q1a q2 d0x0 d1x0 bad) (fun d1x0 => _e 48 p1 p2 p11 p15 p20 p21 p23 p24 p26 p28 q1a q2 d0x0 d1x0 bad))
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b:=by clear * - cas three base hG hj hv hh;omega
   exact _e 49 p9 p11 p15 p18 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a bad
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS3 (fun d0x0 => Or.elim ezS6 (fun d1x0 => _e 50 p6 p8 d0x0 d1x0) (fun d1x0 => Or.elim ezS0 (fun d2x0 => _e 51 p9 p11 p15 p16 p20 p21 p23 p24 q0 q1a q2 q3a d1x0 d2x0 bad) (fun d2x0 => _e 52 p15 p16 p18 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a d2x0 bad))) (fun d0x0 => Or.elim ezS18 (fun d1x0 => Or.elim ezS19 (fun d2x0 => Or.elim ezS0 (fun d3x0 => _e 53 p9 p11 p15 p17 p20 p21 p23 p24 q0 q1a q2 q3a d0x0 d3x0 bad) (fun d3x0 => _e 54 p15 p18 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a d0x0 d3x0 bad)) (fun d2x0 => Or.elim ezS0 (fun d3x0 => _e 55 p9 p11 p15 p17 p20 p21 p23 p24 q0 q1a q2 q3a d2x0 d3x0 bad) (fun d3x0 => _e 56 p11 p15 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a d2x0 d3x0 bad))) (fun d1x0 => Or.elim ezS0 (fun d2x0 => _e 57 p9 p11 p15 p17 p20 p21 p23 p24 q0 q1a q2 q3a d1x0 d2x0 bad) (fun d2x0 => _e 58 p11 p15 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a d1x0 d2x0 bad)))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v-1:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= a-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hG hj hv hh;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hG hj hv hh;omega
   have q5:0 <= r-1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS17 (fun d0x0 => Or.elim ezS0 (fun d1x0 => Or.elim ezS8 (fun d2x0 => Or.elim ezS2 (fun d3x0 => Or.elim ezS20 (fun d4x0 => _e 59 p8 p20 p23 q3 q4 d1x0 d2x0 d3x0 d4x0) (fun d4x0 => _e 60 p1 p2 p11 p15 p20 p21 p23 p24 q1a q2 q3 d1x0 d2x0 d4x0 bad)) (fun d3x0 => Or.elim ezS10 (fun d4x0 => Or.elim ezS21 (fun d5x0 => Or.elim ezS6 (fun d6x0 => _e 61 p8 p20 p23 q3 q4 d1x0 d4x0 d5x0 d6x0) (fun d6x0 => _e 62 p1 p2 p11 p15 p20 p21 p23 p24 q1a q2 q3 d1x0 d3x0 d6x0 bad)) (fun d5x0 => _e 63 p1 p2 p11 p15 p17 p20 p21 p23 p24 q1a q2 q3 d1x0 d5x0 bad)) (fun d4x0 => _e 64 p1 p2 p11 p15 p17 p20 p21 p24 q1a q2 q3a d1x0 d3x0 d4x0 bad))) (fun d2x0 => Or.elim ezS3 (fun d3x0 => _e 65 p8 p18 q0a q3 d3x0) (fun d3x0 => Or.elim ezS16 (fun d4x0 => Or.elim ezS1 (fun d5x0 => _e 66 p1 p2 p11 p13 p24 q1a q2 q5 d1x0 d2x0 d3x0 d4x0 d5x0 bad) (fun d5x0 => _e 13 p21 q3a d5x0)) (fun d4x0 => _e 67 p1 p2 p11 p15 p17 p20 p21 p24 q1a q2 q3 d1x0 d3x0 d4x0 bad)))) (fun d1x0 => Or.elim ezS1 (fun d2x0 => Or.elim ezS3 (fun d3x0 => _e 65 p8 p18 q0a q3 d3x0) (fun d3x0 => _e 68 p1 p2 p15 p20 p23 p24 p26 p28 q1a q2 q3 d1x0 d2x0 d3x0 bad)) (fun d2x0 => _e 13 p21 q3a d2x0))) (fun d0x0 => Or.elim ezS0 (fun d1x0 => _e 69 p1 p2 p11 p15 p17 p20 p21 p23 p24 q1a q2 q3 d0x0 d1x0 bad) (fun d1x0 => _e 70 p1 p2 p15 p19 p20 p21 p24 p26 p28 q1a q2 q3a d0x0 d1x0 bad))
 .have p23:0 <= G-32:=by clear * - hG hj hv hh h fst;omega
  have p24:0 <= -e+j:=by clear * - hG hj hv hh h fst;omega
  have p24a:0 <= e-j:=by clear * - hG hj hv hh h fst;omega
  have p25:0 <= -i-v+e:=by clear * - hG hj hv hh h fst;omega
  have p26:0 <= -r+f+2*t+2:=by clear * - hG hj hv hh h fst;omega
  have p28:0 <= -i-r+w-1:=by clear * - hG hj hv hh h fst;omega
  have p29:0 <= r+w-a-2*G:=by clear * - hG hj hv hh h fst;omega
  have p29a:0 <= -r-w+a+2*G:=by clear * - hG hj hv hh h fst;omega
  have p30:0 <= i-4*v+2*r-w:=by clear * - hG hj hv hh h fst;omega
  have p31:0 <= 5*i+4*r-2*e-5*w+4*G+2:=by clear * - hG hj hv hh h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e-1 /\ 0 <= -e+1):=by
   clear * - base hG hj hv hh
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS22 (fun d0x0 => Or.elim ezS17 (fun d1x0 => Or.elim ezS18 (fun d2x0 => Or.elim ezS9 (fun d3x0 => Or.elim ezS2 (fun d4x0 => _e 71 p9 p23 p29 p31 q0a q2a d3x0 d4x0) (fun d4x0 => Or.elim ezS23 (fun d5x0 => Or.elim ezS21 (fun d6x0 => _e 72 p9 p23 p29 p31 q0a q2a d5x0 d6x0) (fun d6x0 => Or.elim ezS24 (fun d7x0 => Or.elim ezS14 (fun d8x0 => _e 73 p9 p23 p29 p31 q0a q2a d7x0 d8x0) (fun d8x0 => Or.elim ezS25 (fun d9x0 => Or.elim ezS13 (fun d10x0 => _e 74 p9 p23 p29 p31 q0a q2a d9x0 d10x0) (fun d10x0 => Or.elim ezS26 (fun d11x0 => Or.elim ezS19 (fun d12x0 => _e 75 p9 p23 p29 p31 q0a q2a d11x0 d12x0) (fun d12x0 => Or.elim ezS27 (fun d13x0 => _e 76 p9 p23 p29 p31 q0a q2a d2x0 d13x0) (fun d13x0 => Or.elim ezS28 (fun d14x0 => _e 77 p1 p3 p9 p11 p23 p29 q0a q2a d2x0 d11x0 d14x0) (fun d14x0 => _e 78 p1 p2 p3 p15 p21 p24 p26 p29 p30 p31 q2a d2x0 d11x0 d14x0 bad)))) (fun d11x0 => Or.elim ezS28 (fun d12x0 => _e 79 p1 p3 p9 p11 p23 p29 q0a q2a d2x0 d9x0 d12x0) (fun d12x0 => Or.elim ezS16 (fun d13x0 => _e 80 p1 p2 p7 p13 p21 p24 p26 p29 p31 q1a d10x0 d11x0 d12x0 d13x0 bad) (fun d13x0 => _e 81 p9 p29 p31 q0a q2a d2x0 d9x0 d13x0))))) (fun d9x0 => Or.elim ezS28 (fun d10x0 => _e 82 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d7x0 d10x0 bad) (fun d10x0 => Or.elim ezS29 (fun d11x0 => _e 83 p26 d9x0 d11x0) (fun d11x0 => Or.elim ezS16 (fun d12x0 => _e 84 p1 p2 p7 p13 p21 p24 p29 p31 q1a d7x0 d8x0 d10x0 d11x0 d12x0 bad) (fun d12x0 => _e 85 p9 p29 p31 q0a q2a d2x0 d7x0 d12x0)))))) (fun d7x0 => Or.elim ezS28 (fun d8x0 => _e 86 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d5x0 d8x0 bad) (fun d8x0 => Or.elim ezS16 (fun d9x0 => Or.elim ezS1 (fun d10x0 => _e 87 p1 p2 p7 p13 p22 p24 p26 p29a q1a d6x0 d7x0 d8x0 d9x0 d10x0 bad) (fun d10x0 => Or.elim ezS14 (fun d11x0 => _e 88 p21 p23 p29 p31 q0a q2a d5x0 d10x0 d11x0) (fun d11x0 => _e 89 p1 p2 p7 p13 p21 p24 p26 p29 p31 q1a d7x0 d8x0 d9x0 d11x0 bad))) (fun d9x0 => _e 90 p9 p29 p31 q0a q2a d2x0 d5x0 d9x0))))) (fun d5x0 => Or.elim ezS28 (fun d6x0 => _e 91 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d3x0 d6x0 bad) (fun d6x0 => Or.elim ezS16 (fun d7x0 => Or.elim ezS30 (fun d8x0 => _e 92 p26 d5x0 d8x0) (fun d8x0 => Or.elim ezS1 (fun d9x0 => _e 93 p1 p2 p7 p13 p22 p24 p29a q1a d4x0 d5x0 d6x0 d7x0 d8x0 d9x0 bad) (fun d9x0 => Or.elim ezS21 (fun d10x0 => _e 94 p21 p23 p29 p31 q0a q2a d3x0 d9x0 d10x0) (fun d10x0 => _e 95 p1 p2 p7 p13 p21 p24 p29 p31 q1a d3x0 d6x0 d7x0 d8x0 d10x0 bad)))) (fun d7x0 => _e 96 p9 p29 p31 q0a q2a d2x0 d3x0 d7x0))))) (fun d3x0 => Or.elim ezS28 (fun d4x0 => Or.elim ezS31 (fun d5x0 => _e 97 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d4x0 d5x0 bad) (fun d5x0 => Or.elim ezS1 (fun d6x0 => Or.elim ezS11 (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 98 p2 p7 p11 p13 p16 p24 p26 p29a q0a q1a d5x0 d6x0 d7x0 d8x0 bad) (fun d8x0 => _e 99 p1 p3 p9 p11 p28 p29 q0a d4x0 d8x0)) (fun d7x0 => _e 100 p1 p2 p7 p11 p15 p16 p23 p24 p26 p29 q1a d4x0 d6x0 d7x0 bad)) (fun d6x0 => _e 101 p1 p2 p7 p11 p15 p18 p21 p23 p24 p26 p29 q1a d4x0 d6x0 bad))) (fun d4x0 => Or.elim ezS16 (fun d5x0 => Or.elim ezS1 (fun d6x0 => _e 102 p2 p7 p13 p16 p22 p24 p26 p29a q0a q1a d3x0 d4x0 d5x0 d6x0 bad) (fun d6x0 => Or.elim ezS2 (fun d7x0 => _e 1 p18 p21 q0a q2a d6x0 d7x0) (fun d7x0 => Or.elim ezS32 (fun d8x0 => _e 103 p1 p2 p7 p13 p22 p24 p26 p29a q1a d3x0 d4x0 d5x0 d7x0 d8x0 bad) (fun d8x0 => Or.elim ezS21 (fun d9x0 => _e 104 p18 p21 q0a q2a d8x0 d9x0) (fun d9x0 => _e 105 p1 p2 p7 p13 p21 p24 p26 p29 p31 q1a d3x0 d4x0 d5x0 d9x0 bad))))) (fun d5x0 => _e 106 p1 p2 p3 p7 p11 p15 p16 p18 p21 p24 p26 p29 p30 d5x0 bad)))) (fun d2x0 => Or.elim ezS33 (fun d3x0 => Or.elim ezS7 (fun d4x0 => _e 107 p9 p23 p29 p31 q0a q2a d3x0 d4x0) (fun d4x0 => Or.elim ezS28 (fun d5x0 => _e 108 p1 p3 p9 p11 p23 p29 q0a q2a d1x0 d3x0 d5x0) (fun d5x0 => _e 109 p1 p2 p3 p15 p21 p24 p26 p29 p30 p31 q2a d1x0 d3x0 d5x0 bad))) (fun d3x0 => Or.elim ezS28 (fun d4x0 => _e 110 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d2x0 d4x0 bad) (fun d4x0 => Or.elim ezS16 (fun d5x0 => _e 111 p1 p2 p7 p13 p21 p24 p26 p29 p31 q1a d2x0 d3x0 d4x0 d5x0 bad) (fun d5x0 => _e 112 p1 p2 p7 p11 p15 p21 p24 p26 p29 p30 p31 q1a d2x0 d5x0 bad))))) (fun d1x0 => Or.elim ezS34 (fun d2x0 => Or.elim ezS35 (fun d3x0 => _e 113 p9 p23 p29 p31 q0a q2a d2x0 d3x0) (fun d3x0 => Or.elim ezS20 (fun d4x0 => _e 114 p9 p23 p29 p31 q0a q2a d0x0 d4x0) (fun d4x0 => Or.elim ezS28 (fun d5x0 => _e 115 p1 p3 p9 p11 p23 p29 q0a q2a d0x0 d2x0 d5x0) (fun d5x0 => _e 116 p1 p2 p3 p15 p21 p24 p26 p29 p30 p31 q2a d0x0 d2x0 d5x0 bad)))) (fun d2x0 => Or.elim ezS28 (fun d3x0 => _e 117 p1 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q1a d1x0 d3x0 bad) (fun d3x0 => _e 118 p1 p2 p7 p11 p15 p21 p24 p26 p29 p30 p31 q1a d1x0 d3x0 bad)))) (fun d0x0 => _e 119 p1 p2 p7 p11 p15 p19 p21 p23 p24 p26 p29 p31 q1a d0x0 bad)
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS17 (fun d0x0 => Or.elim ezS3 (fun d1x0 => _e 4 p8 p16 q0a d1x0) (fun d1x0 => Or.elim ezS9 (fun d2x0 => Or.elim ezS2 (fun d3x0 => _e 120 p8 p9 p23 p29 p31 q0a d2x0 d3x0) (fun d3x0 => Or.elim ezS23 (fun d4x0 => Or.elim ezS21 (fun d5x0 => _e 121 p8 p9 p23 p29 p31 q0a d4x0 d5x0) (fun d5x0 => Or.elim ezS24 (fun d6x0 => Or.elim ezS14 (fun d7x0 => _e 122 p8 p9 p23 p29 p31 q0a d6x0 d7x0) (fun d7x0 => Or.elim ezS25 (fun d8x0 => Or.elim ezS13 (fun d9x0 => _e 123 p8 p9 p23 p29 p31 q0a d8x0 d9x0) (fun d9x0 => Or.elim ezS26 (fun d10x0 => Or.elim ezS19 (fun d11x0 => _e 124 p8 p9 p23 p29 p31 q0a d10x0 d11x0) (fun d11x0 => Or.elim ezS27 (fun d12x0 => Or.elim ezS18 (fun d13x0 => _e 125 p8 p9 p23 p29 p31 q0a d12x0 d13x0) (fun d13x0 => Or.elim ezS33 (fun d14x0 => Or.elim ezS7 (fun d15x0 => _e 126 p8 p9 p23 p29 p31 q0a d14x0 d15x0) (fun d15x0 => Or.elim ezS36 (fun d16x0 => _e 127 p8 p9 p23 p29 p31 q0a d0x0 d16x0) (fun d16x0 => Or.elim ezS28 (fun d17x0 => _e 128 p1 p3 p8 p9 p11 p23 p29 q0a d0x0 d14x0 d17x0) (fun d17x0 => _e 129 p1 p2 p3 p8 p15 p21 p24 p26 p29 p30 p31 d0x0 d14x0 d17x0 bad)))) (fun d14x0 => Or.elim ezS28 (fun d15x0 => _e 130 p1 p3 p8 p9 p11 p23 p29 q0a d0x0 d12x0 d15x0) (fun d15x0 => _e 131 p1 p2 p9 p11 p15 p21 p24 p26 p29 p31 q1a q2 d12x0 d15x0 bad)))) (fun d12x0 => Or.elim ezS28 (fun d13x0 => _e 132 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d10x0 d13x0 bad) (fun d13x0 => Or.elim ezS18 (fun d14x0 => _e 133 p1 p2 p3 p8 p15 p21 p24 p26 p29 p30 p31 d10x0 d13x0 d14x0 bad) (fun d14x0 => _e 134 p1 p2 p11 p15 p21 p24 p26 p29 p31 q1a q2 d12x0 d13x0 d14x0 bad))))) (fun d10x0 => Or.elim ezS28 (fun d11x0 => _e 135 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d8x0 d11x0 bad) (fun d11x0 => Or.elim ezS19 (fun d12x0 => Or.elim ezS16 (fun d13x0 => _e 136 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d9x0 d10x0 d11x0 d13x0 bad) (fun d13x0 => _e 137 p8 p9 p29 p31 q0a d8x0 d12x0 d13x0)) (fun d12x0 => Or.elim ezS16 (fun d13x0 => _e 138 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d10x0 d11x0 d12x0 d13x0 bad) (fun d13x0 => _e 139 p8 p9 p29 p31 q0a d0x0 d8x0 d13x0)))))) (fun d8x0 => Or.elim ezS28 (fun d9x0 => _e 140 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d6x0 d9x0 bad) (fun d9x0 => Or.elim ezS13 (fun d10x0 => Or.elim ezS16 (fun d11x0 => _e 141 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d7x0 d8x0 d9x0 d11x0 bad) (fun d11x0 => _e 142 p8 p9 p29 p31 q0a d6x0 d10x0 d11x0)) (fun d10x0 => Or.elim ezS16 (fun d11x0 => _e 143 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d8x0 d9x0 d10x0 d11x0 bad) (fun d11x0 => _e 144 p8 p9 p29 p31 q0a d0x0 d6x0 d11x0)))))) (fun d6x0 => Or.elim ezS28 (fun d7x0 => _e 145 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d4x0 d7x0 bad) (fun d7x0 => Or.elim ezS14 (fun d8x0 => Or.elim ezS16 (fun d9x0 => _e 146 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d5x0 d6x0 d7x0 d9x0 bad) (fun d9x0 => _e 147 p8 p9 p29 p31 q0a d4x0 d8x0 d9x0)) (fun d8x0 => Or.elim ezS16 (fun d9x0 => _e 148 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d6x0 d7x0 d8x0 d9x0 bad) (fun d9x0 => _e 149 p8 p9 p29 p31 q0a d0x0 d4x0 d9x0)))))) (fun d4x0 => Or.elim ezS28 (fun d5x0 => _e 150 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d2x0 d5x0 bad) (fun d5x0 => Or.elim ezS21 (fun d6x0 => Or.elim ezS30 (fun d7x0 => _e 92 p26 d4x0 d7x0) (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 151 p1 p2 p13 p21 p24 p29 p31 q1a q2 d2x0 d3x0 d5x0 d7x0 d8x0 bad) (fun d8x0 => _e 152 p8 p9 p29 p31 q0a d2x0 d6x0 d8x0))) (fun d6x0 => Or.elim ezS37 (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 153 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d4x0 d5x0 d6x0 d8x0 bad) (fun d8x0 => _e 154 p1 p3 p8 p9 p11 p29 q0a d0x0 d2x0 d7x0 d8x0)) (fun d7x0 => _e 155 p1 p2 p9 p11 p15 p21 p24 p26 p29 p31 q1a q2 d2x0 d7x0 bad)))))) (fun d2x0 => Or.elim ezS28 (fun d3x0 => Or.elim ezS31 (fun d4x0 => _e 156 p1 p2 p9 p11 p15 p21 p23 p24 p26 p29 q1a q2 d3x0 d4x0 bad) (fun d4x0 => _e 157 p1 p2 p11 p15 p21 p23 p24 p26 p29 q1a q2 d1x0 d3x0 d4x0 bad)) (fun d3x0 => Or.elim ezS16 (fun d4x0 => Or.elim ezS38 (fun d5x0 => _e 158 p1 p2 p13 p24 p26 p31 q1a q2 d1x0 d2x0 d3x0 d4x0 d5x0 bad) (fun d5x0 => Or.elim ezS2 (fun d6x0 => _e 159 p8 p18 p21 q0a d5x0 d6x0) (fun d6x0 => _e 160 p1 p2 p13 p21 p24 p26 p29 p31 q1a q2 d2x0 d3x0 d4x0 d6x0 bad))) (fun d4x0 => _e 161 p1 p2 p11 p15 p21 p24 p26 p29 p30 p31 q1a q2 d1x0 d4x0 bad))))) (fun d0x0 => Or.elim ezS34 (fun d1x0 => Or.elim ezS35 (fun d2x0 => _e 162 p8 p9 p23 p29 p31 q0a d1x0 d2x0) (fun d2x0 => _e 163 p1 p2 p11 p15 p21 p23 p24 p26 p29 p30 p31 q1a q2 d2x0 bad)) (fun d1x0 => _e 164 p1 p2 p11 p15 p21 p23 p24 p26 p29 p31 q1a q2 d0x0 d1x0 bad))
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS28 (fun d0x0 => _e 165 p9 p11 p15 p18 p21 p23 p24 p26 p29 q0 q1a q2 q3a d0x0 bad) (fun d0x0 => _e 166 p11 p15 p18 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 bad)
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS28 (fun d0x0 => _e 167 p9 p11 p15 p16 p21 p23 p24 p26 p29 q0 q1a q2 q3a d0x0 bad) (fun d0x0 => Or.elim ezS37 (fun d1x0 => Or.elim ezS3 (fun d2x0 => Or.elim ezS39 (fun d3x0 => _e 168 p3 p8 p15 p18 p21 p24 p26 p29 p30 q0 q3a d0x0 d2x0 d3x0 bad) (fun d3x0 => Or.elim ezS16 (fun d4x0 => _e 169 p13 p16 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d3x0 d4x0 bad) (fun d4x0 => _e 170 p9 p11 p15 p16 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d4x0 bad))) (fun d2x0 => Or.elim ezS39 (fun d3x0 => Or.elim ezS9 (fun d4x0 => Or.elim ezS2 (fun d5x0 => _e 171 p3 p8 p15 p21 p23 p24 p26 p29 p30 q0 q3a d0x0 d4x0 d5x0 bad) (fun d5x0 => Or.elim ezS21 (fun d6x0 => Or.elim ezS16 (fun d7x0 => _e 172 p13 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d5x0 d7x0 bad) (fun d7x0 => _e 173 p8 p9 p10 p29 q0a d1x0 d4x0 d6x0 d7x0)) (fun d6x0 => Or.elim ezS23 (fun d7x0 => Or.elim ezS14 (fun d8x0 => Or.elim ezS16 (fun d9x0 => _e 174 p13 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d6x0 d9x0 bad) (fun d9x0 => _e 175 p8 p9 p10 p29 q0a d1x0 d7x0 d8x0 d9x0)) (fun d8x0 => Or.elim ezS24 (fun d9x0 => Or.elim ezS13 (fun d10x0 => Or.elim ezS16 (fun d11x0 => _e 176 p13 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d8x0 d11x0 bad) (fun d11x0 => _e 177 p8 p9 p10 p29 q0a d1x0 d9x0 d10x0 d11x0)) (fun d10x0 => Or.elim ezS25 (fun d11x0 => Or.elim ezS19 (fun d12x0 => _e 178 p3 p8 p15 p21 p24 p26 p29 p30 p31 q0 q3a d0x0 d11x0 d12x0 bad) (fun d12x0 => Or.elim ezS26 (fun d13x0 => _e 179 p11 p15 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d13x0 bad) (fun d13x0 => _e 180 p11 p15 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d12x0 d13x0 bad))) (fun d11x0 => Or.elim ezS16 (fun d12x0 => _e 181 p13 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d10x0 d11x0 d12x0 bad) (fun d12x0 => _e 182 p9 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d9x0 d12x0 bad)))) (fun d9x0 => Or.elim ezS16 (fun d10x0 => _e 183 p13 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d8x0 d9x0 d10x0 bad) (fun d10x0 => _e 184 p9 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d7x0 d10x0 bad)))) (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 185 p13 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d6x0 d7x0 d8x0 bad) (fun d8x0 => _e 186 p9 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d4x0 d8x0 bad))))) (fun d4x0 => Or.elim ezS2 (fun d5x0 => Or.elim ezS16 (fun d6x0 => _e 187 p13 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d2x0 d4x0 d6x0 bad) (fun d6x0 => _e 188 p8 p9 p10 p29 q0a d1x0 d3x0 d5x0 d6x0)) (fun d5x0 => Or.elim ezS40 (fun d6x0 => Or.elim ezS16 (fun d7x0 => _e 189 p13 p22 p24 p26 p29a q0 q1a q2 q3a d0x0 d4x0 d5x0 d6x0 d7x0 bad) (fun d7x0 => _e 190 p9 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d3x0 d7x0 bad)) (fun d6x0 => Or.elim ezS14 (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 191 p13 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d3x0 d6x0 d8x0 bad) (fun d8x0 => _e 192 p8 p9 p10 p29 q0a d1x0 d3x0 d7x0 d8x0)) (fun d7x0 => Or.elim ezS16 (fun d8x0 => _e 193 p13 p21 p24 p26 p29 p31 q0 q1a q2 q3a d0x0 d4x0 d7x0 d8x0 bad) (fun d8x0 => _e 194 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d3x0 d6x0 d8x0 bad)))))) (fun d3x0 => Or.elim ezS16 (fun d4x0 => _e 195 p13 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d2x0 d3x0 d4x0 bad) (fun d4x0 => _e 196 p9 p11 p15 p21 p24 p26 p29 q0 q1a q2 q3a d1x0 d2x0 d4x0 bad)))) (fun d1x0 => _e 197 p11 p15 p18 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d1x0 bad))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v-1:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= a-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hG hj hv hh;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hG hj hv hh;omega
   have q5:0 <= r-1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS7 (fun d0x0 => Or.elim ezS3 (fun d1x0 => _e 65 p8 p18 q0a q3 d1x0) (fun d1x0 => Or.elim ezS28 (fun d2x0 => Or.elim ezS1 (fun d3x0 => _e 198 p1 p2 p11 p15 p23 p24 p26 p29 q1a q2 q3 d1x0 d2x0 d3x0 bad) (fun d3x0 => _e 13 p21 q3a d3x0)) (fun d2x0 => Or.elim ezS31 (fun d3x0 => Or.elim ezS16 (fun d4x0 => _e 199 p1 p2 p13 p21 p24 p26 p29a p30 q1 q2 q3a d1x0 d2x0 d4x0 bad) (fun d4x0 => _e 200 p8 p29 p31 q0a q3 d0x0 d3x0 d4x0)) (fun d3x0 => Or.elim ezS16 (fun d4x0 => _e 201 p1 p2 p13 p21 p24 p26 p29a q1a q2 q3a d1x0 d2x0 d3x0 d4x0 bad) (fun d4x0 => _e 202 p1 p2 p11 p15 p21 p24 p26 p29 p30 q1 q2 q3a d1x0 d4x0 bad))))) (fun d0x0 => Or.elim ezS28 (fun d1x0 => _e 203 p1 p2 p11 p15 p21 p23 p24 p26 p29 q1a q2 q3 d0x0 d1x0 bad) (fun d1x0 => _e 204 p1 p2 p11 p15 p21 p24 p26 p29 p30 q1 q2 q3a d0x0 d1x0 bad))
theorem PointEven74.ez1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0 <= 100000000*i-88854999*b-25572708*v+7840745*k+5078427*r-12579181*e-4738443*w+5035925*c+19793090*j-5439642*G+5439648*f+5439650*t-5779622*(a/2):=by
 let u:=a/2
 let _e:=ezUse i b v k r e w a c j G f t u
 by_contra! bad
 obtain ⟨base,three,ords,fst,br⟩:=p
 have ezS0:(0 <= -k+r-w) \/ (0 <= k-r+w-16):=by clear * - ords fst h u;omega
 have ezS1:(0 <= -u) \/ (0 <= u-1):=by clear * - ords fst h u;omega
 have ezS2:(0 <= e-f-2) \/ (0 <= -e+f):=by clear * - ords fst h u;omega
 have ezS3:(0 <= -k+r-w-16) \/ (0 <= k-r+w):=by clear * - ords fst h u;omega
 have ezS4:(0 <= -t) \/ (0 <= t-2):=by clear * - ords fst h u;omega
 have ezS5:(0 <= e-f) \/ (0 <= -e+f-2):=by clear * - ords fst h u;omega
 have ezS6:(0 <= -r+f) \/ (0 <= r-f-2):=by clear * - ords fst h u;omega
 have ezS7:(0 <= -t+30) \/ (0 <= t-32):=by clear * - ords fst h u;omega
 have ezS8:(0 <= e-f+14) \/ (0 <= -e+f-16):=by clear * - ords fst h u;omega
 have ezS9:(0 <= -t+28) \/ (0 <= t-30):=by clear * - ords fst h u;omega
 have ezS10:(0 <= -r+f+4) \/ (0 <= r-f-6):=by clear * - ords fst h u;omega
 have ezS11:(0 <= -G+32) \/ (0 <= G-64):=by clear * - ords fst h u;omega
 have ezS12:(0 <= -w+1) \/ (0 <= w-2):=by clear * - ords fst h u;omega
 have ezS13:(0 <= e-f+6) \/ (0 <= -e+f-8):=by clear * - ords fst h u;omega
 have ezS14:(0 <= -t+26) \/ (0 <= t-28):=by clear * - ords fst h u;omega
 have ezS15:(0 <= e-f+2) \/ (0 <= -e+f-4):=by clear * - ords fst h u;omega
 have ezS16:(0 <= -r+f+2) \/ (0 <= r-f-4):=by clear * - ords fst h u;omega
 have ezS17:(0 <= -t+24) \/ (0 <= t-26):=by clear * - ords fst h u;omega
 have ezS18:(0 <= e-f+4) \/ (0 <= -e+f-6):=by clear * - ords fst h u;omega
 have ezS19:(0 <= -a) \/ (0 <= a-1):=by clear * - ords fst h u;omega
 have ezS20:(0 <= e-f+10) \/ (0 <= -e+f-12):=by clear * - ords fst h u;omega
 have ezS21:(0 <= -r+f+20) \/ (0 <= r-f-22):=by clear * - ords fst h u;omega
 have ezS22:(0 <= -k+r-w+32) \/ (0 <= k-r+w-48):=by clear * - ords fst h u;omega
 have ezS23:(0 <= -r+f+18) \/ (0 <= r-f-20):=by clear * - ords fst h u;omega
 have ezS24:(0 <= -r+f+16) \/ (0 <= r-f-18):=by clear * - ords fst h u;omega
 have ezS25:(0 <= -t+8) \/ (0 <= t-10):=by clear * - ords fst h u;omega
 have ezS26:(0 <= -r+f+22) \/ (0 <= r-f-24):=by clear * - ords fst h u;omega
 have ezS27:(0 <= -u+2) \/ (0 <= u-3):=by clear * - ords fst h u;omega
 have ezS28:(0 <= -r+f+24) \/ (0 <= r-f-26):=by clear * - ords fst h u;omega
 have ezS29:(0 <= -t+10) \/ (0 <= t-12):=by clear * - ords fst h u;omega
 have ezS30:(0 <= -k+r-w+16) \/ (0 <= k-r+w-32):=by clear * - ords fst h u;omega
 have ezS31:(0 <= -r+f+26) \/ (0 <= r-f-28):=by clear * - ords fst h u;omega
 have ezS32:(0 <= -r+f+14) \/ (0 <= r-f-16):=by clear * - ords fst h u;omega
 have ezS33:(0 <= -r+f+12) \/ (0 <= r-f-14):=by clear * - ords fst h u;omega
 have ezS34:(0 <= e-f+8) \/ (0 <= -e+f-10):=by clear * - ords fst h u;omega
 have ezS35:(0 <= -r+f+10) \/ (0 <= r-f-12):=by clear * - ords fst h u;omega
 have ezS36:(0 <= -r+f+8) \/ (0 <= r-f-10):=by clear * - ords fst h u;omega
 have ezS37:(0 <= e-f+12) \/ (0 <= -e+f-14):=by clear * - ords fst h u;omega
 have ezS38:(0 <= -r+f+6) \/ (0 <= r-f-8):=by clear * - ords fst h u;omega
 have ezS39:(0 <= -k+r-w+48) \/ (0 <= k-r+w-64):=by clear * - ords fst h u;omega
 have p0:0 <= i:=by clear * - base;omega
 have p1:0 <= b:=by clear * - base;omega
 have p2:0 <= i-b:=by clear * - base;omega
 have p3:0 <= v:=by clear * - base;omega
 have p4:0 <= -i-v+1:=by clear * - base;omega
 have p5:0 <= i+k:=by clear * - base;omega
 have p6:0 <= r:=by clear * - base;omega
 have p7:0 <= e:=by clear * - base;omega
 have p8:0 <= -e+1:=by clear * - base;omega
 have p9:0 <= a:=by clear * - base;omega
 have p10:0 <= 6*i+4*k+r-2*w:=by clear * - base;omega
 have p11:0 <= 3*i-b-4*v+2*k-w:=by clear * - base;omega
 have p12:0 <= G:=by clear * - ords;omega
 have p13:0 <= c:=by clear * - ords;omega
 have p14:0 <= -c+G:=by clear * - ords;omega
 have p15:0 <= c-G+32:=by clear * - ords;omega
 have p16:0 <= i+f:=by clear * - fst;omega
 have p17:0 <= r-f:=by clear * - fst;omega
 have p18:0 <= i-a+2*f+1:=by clear * - fst;omega
 have p19:0 <= t:=by clear * - h u;omega
 have p20:0 <= w-a-G+f+t+1:=by clear * - h u;omega
 have p21:0 <= a-2*u:=by clear * - h u;omega
 have p22:0 <= -a+2*u+1:=by clear * - h u;omega
 rcases br with hg|⟨hG,hj,hv,hh|hh⟩
 .have p23:0 <= G:=by clear * - hg h fst;omega
  have p23a:0 <= -G:=by clear * - hg h fst;omega
  have p24:0 <= j:=by clear * - hg h fst;omega
  have p24a:0 <= -j:=by clear * - hg h fst;omega
  have p25:0 <= 2*i-2*w+a:=by clear * - hg h fst;omega
  have p26:0 <= i+r-w:=by clear * - hg h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e /\ 0 <= -e):=by
   clear * - base hg
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS0 (fun d0x0 => Or.elim ezS1 (fun d1x0 => _e 205 p2 p5 p6 p13 p16 p19 p23a p24 q0a q1a q2a d0x0 d1x0 bad) (fun d1x0 => _e 206 p2 p11 p13 p14 p17 p18 p20 p21 p24 q0a q1a q2a d0x0 d1x0 bad)) (fun d0x0 => _e 207 p2 p13 p16 p18 p19 p20 p21 p23a p24 p26 q0a q1a q2a d0x0 bad)
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e-1:=by clear * - cas three base hg;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hg;omega
   have q3:0 <= r-w-1:=by clear * - cas three base hg;omega
   have q4:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS2 (fun d0x0 => _e 4 p8 p16 q0a d0x0) (fun d0x0 => Or.elim ezS3 (fun d1x0 => _e 208 p2 p5 p8 p11 p13 p19 p20 p21 p23a p24 q0a q1a d0x0 d1x0 bad) (fun d1x0 => Or.elim ezS4 (fun d2x0 => Or.elim ezS5 (fun d3x0 => Or.elim ezS6 (fun d4x0 => _e 209 p1 p2 p8 p13 p19 p20 p21 p23a p24 q1a q3 d0x0 d1x0 d4x0 bad) (fun d4x0 => _e 210 p2 p8 p13 p18 p19 p21 p23a p24 p25 q0a q1a d0x0 d1x0 d4x0 bad)) (fun d3x0 => _e 211 p1 p2 p8 p11 p13 p17 p19 p20 p21 p23a p24 q1a q3 d3x0 bad)) (fun d2x0 => _e 212 p1 p2 p8 p13 p17 p18 p21 p23a p24 q1a q3 d0x0 d1x0 d2x0 bad)))
  .have q0:0 <= i-1:=by clear * - cas three base hg;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= b:=by clear * - cas three base hg;omega
   have q3a:0 <= -b:=by clear * - cas three base hg;omega
   have q4:0 <= k+w+1:=by clear * - cas three base hg;omega
   exact _e 213 p6 p10 p13 p17 p18 p19 p21 p23a p24 p26 q0 q1a q2a q3a bad
  .have q0:0 <= i-1:=by clear * - cas three base hg;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hg;omega
   have q1:0 <= v:=by clear * - cas three base hg;omega
   have q1a:0 <= -v:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= b-1:=by clear * - cas three base hg;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hg;omega
   have q4:0 <= k+w+1:=by clear * - cas three base hg;omega
   exact Or.elim ezS2 (fun d0x0 => _e 214 p9 p18 q0a q2a d0x0) (fun d0x0 => Or.elim ezS0 (fun d1x0 => Or.elim ezS1 (fun d2x0 => _e 215 p6 p11 p13 p19 p23a p24 q0 q1a q2a q3a d0x0 d1x0 d2x0 bad) (fun d2x0 => Or.elim ezS4 (fun d3x0 => Or.elim ezS5 (fun d4x0 => Or.elim ezS6 (fun d5x0 => _e 216 p3 p11 p12 p20 p21 q0a q2a q3 d1x0 d2x0 d3x0 d4x0 d5x0) (fun d5x0 => _e 217 p11 p13 p18 p19 p21 p23a p24 p25 q0 q1a q2a q3a d0x0 d5x0 bad)) (fun d4x0 => _e 218 p11 p13 p17 p19 p20 p21 p23a p24 q0 q1a q2a q3a d1x0 d4x0 bad)) (fun d3x0 => _e 219 p6 p11 p13 p17 p18 p21 p23a p24 q0 q1a q2a q3a d1x0 d3x0 bad))) (fun d1x0 => _e 220 p13 p18 p19 p20 p21 p23a p24 p26 q0 q1a q2a q3a d0x0 d1x0 bad))
  .have q0:0 <= i:=by clear * - cas three base hg;omega
   have q0a:0 <= -i:=by clear * - cas three base hg;omega
   have q1:0 <= v-1:=by clear * - cas three base hg;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hg;omega
   have q2:0 <= e:=by clear * - cas three base hg;omega
   have q2a:0 <= -e:=by clear * - cas three base hg;omega
   have q3:0 <= a-1:=by clear * - cas three base hg;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hg;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hg;omega
   have q5:0 <= r-1:=by clear * - cas three base hg;omega
   have q6:0 <= r-2:=by clear * - cas three base hg;omega
   have q7:0 <= -w:=by clear * - cas three base hg;omega
   have q8:0 <= k+w:=by clear * - cas three base hg;omega
   exact Or.elim ezS1 (fun d0x0 => _e 221 p2 p11 p13 p16 p19 p23a p24 q0a q1a q2a q6 q7 d0x0 bad) (fun d0x0 => _e 13 p21 q3a d0x0)
 .have p23:0 <= G-32:=by clear * - hG hj hv hh h fst;omega
  have p24:0 <= -e+j:=by clear * - hG hj hv hh h fst;omega
  have p24a:0 <= e-j:=by clear * - hG hj hv hh h fst;omega
  have p25:0 <= -i-v+e:=by clear * - hG hj hv hh h fst;omega
  have p26:0 <= -r+f+2*t+2:=by clear * - hG hj hv hh h fst;omega
  have p28:0 <= i+r-w:=by clear * - hG hj hv hh h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e-1 /\ 0 <= -e+1):=by
   clear * - base hG hj hv hh
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS7 (fun d0x0 => Or.elim ezS8 (fun d1x0 => Or.elim ezS5 (fun d2x0 => Or.elim ezS6 (fun d3x0 => _e 14 p9 p20 p23 p28 q0a q2a d0x0 d2x0 d3x0) (fun d3x0 => Or.elim ezS0 (fun d4x0 => Or.elim ezS9 (fun d5x0 => Or.elim ezS10 (fun d6x0 => _e 222 p1 p3 p9 p11 p20 p23 q0a q2a d2x0 d4x0 d5x0 d6x0) (fun d6x0 => _e 223 p2 p9 p11 p15 p16 p20 p21 p23 p24 q0a q1a d2x0 d4x0 d6x0 bad)) (fun d5x0 => Or.elim ezS1 (fun d6x0 => Or.elim ezS11 (fun d7x0 => Or.elim ezS12 (fun d8x0 => Or.elim ezS3 (fun d9x0 => _e 224 p2 p3 p9 p11 p13 p16 p20 p23 p24 q0a d0x0 d2x0 d6x0 d9x0 bad) (fun d9x0 => _e 225 p2 p13 p16 p24 q0a q1a d2x0 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0 bad)) (fun d8x0 => _e 226 p2 p3 p11 p13 p16 p24 q0a d2x0 d4x0 d5x0 d6x0 d7x0 d8x0 bad)) (fun d7x0 => _e 227 p2 p3 p9 p11 p15 p16 p20 p24 q0a d0x0 d2x0 d4x0 d6x0 d7x0 bad)) (fun d6x0 => _e 228 p18 p21 q0a q2a d2x0 d6x0))) (fun d4x0 => _e 229 p2 p15 p16 p18 p20 p21 p23 p24 p26 p28 q0a q1a d2x0 d4x0 bad))) (fun d2x0 => Or.elim ezS0 (fun d3x0 => Or.elim ezS13 (fun d4x0 => Or.elim ezS14 (fun d5x0 => Or.elim ezS15 (fun d6x0 => Or.elim ezS16 (fun d7x0 => _e 230 p1 p3 p9 p11 p20 p23 q0a q2a d3x0 d5x0 d6x0 d7x0) (fun d7x0 => _e 231 p2 p7 p9 p11 p15 p20 p21 p23 p24 q0a q1a d2x0 d3x0 d7x0 bad)) (fun d6x0 => Or.elim ezS17 (fun d7x0 => Or.elim ezS18 (fun d8x0 => Or.elim ezS6 (fun d9x0 => _e 232 p1 p3 p9 p11 p20 p23 q0a q2a d3x0 d7x0 d8x0 d9x0) (fun d9x0 => _e 233 p2 p7 p9 p11 p15 p20 p21 p23 p24 q0a q1a d3x0 d6x0 d9x0 bad)) (fun d8x0 => _e 234 p2 p7 p9 p11 p15 p17 p20 p21 p23 p24 q0a q1a d3x0 d8x0 bad)) (fun d7x0 => _e 235 p1 p2 p7 p11 p15 p17 p20 p21 p23 p24 q1a d3x0 d6x0 d7x0 bad))) (fun d5x0 => Or.elim ezS1 (fun d6x0 => Or.elim ezS19 (fun d7x0 => Or.elim ezS12 (fun d8x0 => Or.elim ezS3 (fun d9x0 => _e 236 p2 p5 p7 p9 p11 p15 p20 p23 p24 q0a q1a d5x0 d6x0 d9x0 bad) (fun d9x0 => _e 237 p1 p2 p7 p9 p15 p17 p20 p24 q1a d2x0 d5x0 d6x0 d8x0 d9x0 bad)) (fun d8x0 => _e 238 p2 p3 p7 p9 p11 p15 p20 p24 q0a d2x0 d3x0 d5x0 d6x0 d8x0 bad)) (fun d7x0 => _e 239 p2 p7 p11 p15 p17 p20 p23 p24 q0a q1a d2x0 d3x0 d6x0 d7x0 bad)) (fun d6x0 => _e 240 p2 p7 p11 p15 p17 p20 p21 p23 p24 q0a q1a d2x0 d3x0 d6x0 bad))) (fun d4x0 => _e 241 p2 p7 p9 p11 p15 p17 p20 p21 p23 p24 q0a q1a d3x0 d4x0 bad)) (fun d3x0 => _e 242 p2 p7 p15 p18 p20 p21 p23 p24 p26 p28 q0a q1a d2x0 d3x0 bad))) (fun d1x0 => Or.elim ezS0 (fun d2x0 => _e 243 p2 p7 p9 p11 p15 p17 p20 p21 p23 p24 q0a q1a d1x0 d2x0 bad) (fun d2x0 => _e 244 p2 p7 p11 p15 p20 p21 p23 p24 p26 p28 q0a q1a d1x0 d2x0 bad))) (fun d0x0 => Or.elim ezS1 (fun d1x0 => Or.elim ezS11 (fun d2x0 => _e 245 p2 p6 p7 p10 p13 p16 p24 p28 q0a q1a d0x0 d1x0 d2x0 bad) (fun d2x0 => _e 246 p2 p7 p9 p11 p15 p16 p20 p24 p28 q0a q1a d0x0 d1x0 d2x0 bad)) (fun d1x0 => Or.elim ezS5 (fun d2x0 => _e 1 p18 p21 q0a q2a d1x0 d2x0) (fun d2x0 => _e 247 p2 p7 p11 p15 p17 p20 p21 p23 p24 p28 q0a q1a d0x0 d2x0 bad)))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS2 (fun d0x0 => _e 4 p8 p16 q0a d0x0) (fun d0x0 => Or.elim ezS8 (fun d1x0 => Or.elim ezS0 (fun d2x0 => _e 248 p2 p9 p11 p15 p17 p20 p21 p23 p24 q0a q1a q2 d0x0 d2x0 bad) (fun d2x0 => _e 249 p2 p15 p18 p20 p21 p23 p24 p26 p28 q0a q1a q2 d0x0 d2x0 bad)) (fun d1x0 => Or.elim ezS0 (fun d2x0 => _e 250 p2 p9 p11 p15 p17 p20 p21 p23 p24 q0a q1a q2 d1x0 d2x0 bad) (fun d2x0 => _e 251 p2 p11 p15 p20 p21 p23 p24 p26 p28 q0a q1a q2 d1x0 d2x0 bad)))
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b:=by clear * - cas three base hG hj hv hh;omega
   exact _e 252 p9 p11 p15 p18 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a bad
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS0 (fun d0x0 => _e 253 p6 p9 p11 p15 p17 p20 p21 p23 p24 q0 q1a q2 q3a d0x0 bad) (fun d0x0 => _e 254 p9 p15 p18 p20 p21 p23 p24 p26 p28 q0 q1a q2 q3a d0x0 bad)
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v-1:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= a-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hG hj hv hh;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hG hj hv hh;omega
   have q5:0 <= r-1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS8 (fun d0x0 => Or.elim ezS0 (fun d1x0 => _e 255 p2 p11 p15 p17 p20 p21 p23 p24 q0a q1a q2 q3 q5 d1x0 bad) (fun d1x0 => Or.elim ezS1 (fun d2x0 => Or.elim ezS20 (fun d3x0 => Or.elim ezS2 (fun d4x0 => _e 65 p8 p18 q0a q3 d4x0) (fun d4x0 => Or.elim ezS21 (fun d5x0 => Or.elim ezS5 (fun d6x0 => _e 256 p2 p15 p20 p23 p24 p28 q0a q1a q2 q3 d1x0 d2x0 d5x0 d6x0 bad) (fun d6x0 => _e 257 p2 p15 p20 p23 p24 p26 p28 q0a q1a q2 q3 d1x0 d2x0 d6x0 bad)) (fun d5x0 => Or.elim ezS11 (fun d6x0 => _e 258 p2 p13 p24 p26 p28 q0a q1a q2 d1x0 d2x0 d4x0 d5x0 d6x0 bad) (fun d6x0 => _e 259 p2 p11 p15 p20 p24 p26 p28 q0a q1a q2 q3 d2x0 d4x0 d6x0 bad)))) (fun d3x0 => _e 260 p2 p15 p20 p23 p24 p26 p28 q0a q1a q2 q3 d1x0 d2x0 d3x0 bad)) (fun d2x0 => _e 13 p21 q3a d2x0))) (fun d0x0 => Or.elim ezS0 (fun d1x0 => _e 261 p2 p11 p15 p17 p20 p21 p23 p24 q0a q1a q2 q3 d0x0 d1x0 bad) (fun d1x0 => _e 262 p2 p15 p19 p20 p21 p24 p26 p28 q0a q1a q2 q3a d0x0 d1x0 bad))
 .have p23:0 <= G-32:=by clear * - hG hj hv hh h fst;omega
  have p24:0 <= -e+j:=by clear * - hG hj hv hh h fst;omega
  have p24a:0 <= e-j:=by clear * - hG hj hv hh h fst;omega
  have p25:0 <= -i-v+e:=by clear * - hG hj hv hh h fst;omega
  have p26:0 <= -r+f+2*t+2:=by clear * - hG hj hv hh h fst;omega
  have p28:0 <= -i-r+w-1:=by clear * - hG hj hv hh h fst;omega
  have p29:0 <= r+w-a-2*G:=by clear * - hG hj hv hh h fst;omega
  have p29a:0 <= -r-w+a+2*G:=by clear * - hG hj hv hh h fst;omega
  have p30:0 <= i-4*v+2*r-w:=by clear * - hG hj hv hh h fst;omega
  have p31:0 <= 5*i+4*r-2*e-5*w+4*G+2:=by clear * - hG hj hv hh h fst;omega
  have cs:(0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e /\ 0 <= -e) \/ (0 <= i /\ 0 <= -i /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b /\ 0 <= -b) \/ (0 <= i-1 /\ 0 <= -i+1 /\ 0 <= v /\ 0 <= -v /\ 0 <= e-1 /\ 0 <= -e+1 /\ 0 <= b-1 /\ 0 <= -b+1) \/ (0 <= i /\ 0 <= -i /\ 0 <= v-1 /\ 0 <= -v+1 /\ 0 <= e-1 /\ 0 <= -e+1):=by
   clear * - base hG hj hv hh
   by_cases hi:i=1
   .by_cases hb:b=1
    .right; right; right; left; omega
    .right; right; left; omega
   by_cases hvv:v=1
   .right; right; right; right; omega
   by_cases he:e=1
   .right; left; omega
   .left; omega
  rcases cs with cas|cas|cas|cas|cas
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS21 (fun d0x0 => Or.elim ezS5 (fun d1x0 => _e 71 p9 p23 p29 p31 q0a q2a d0x0 d1x0) (fun d1x0 => Or.elim ezS22 (fun d2x0 => _e 263 p2 p7 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a d0x0 d2x0 bad) (fun d2x0 => Or.elim ezS11 (fun d3x0 => Or.elim ezS23 (fun d4x0 => Or.elim ezS15 (fun d5x0 => _e 72 p9 p23 p29 p31 q0a q2a d4x0 d5x0) (fun d5x0 => Or.elim ezS24 (fun d6x0 => _e 264 p2 p7 p13 p21 p24 p26 p29 p30 p31 q0a q1a d2x0 d3x0 d6x0 bad) (fun d6x0 => Or.elim ezS1 (fun d7x0 => _e 265 p1 p2 p7 p13 p22 p24 p26 p29a q1a d2x0 d3x0 d5x0 d6x0 d7x0 bad) (fun d7x0 => Or.elim ezS18 (fun d8x0 => _e 88 p21 p23 p29 p31 q0a q2a d4x0 d7x0 d8x0) (fun d8x0 => _e 266 p2 p7 p13 p21 p24 p26 p29 p31 q0a q1a d2x0 d3x0 d6x0 d8x0 bad))))) (fun d4x0 => Or.elim ezS25 (fun d5x0 => _e 92 p26 d4x0 d5x0) (fun d5x0 => Or.elim ezS1 (fun d6x0 => _e 267 p1 p2 p7 p13 p22 p24 p29a q1a d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 bad) (fun d6x0 => Or.elim ezS15 (fun d7x0 => _e 94 p21 p23 p29 p31 q0a q2a d0x0 d6x0 d7x0) (fun d7x0 => _e 268 p2 p7 p13 p21 p24 p29 p31 q0a q1a d0x0 d2x0 d3x0 d5x0 d7x0 bad))))) (fun d3x0 => _e 269 p2 p3 p7 p9 p11 p15 p21 p24 p26 p29 p30 q0a d0x0 d3x0 bad)))) (fun d0x0 => Or.elim ezS26 (fun d1x0 => Or.elim ezS22 (fun d2x0 => Or.elim ezS15 (fun d3x0 => _e 270 p1 p3 p9 p11 p23 p29 q0a q2a d1x0 d2x0 d3x0) (fun d3x0 => _e 271 p1 p2 p7 p11 p15 p21 p23 p24 p26 p29 q1a d0x0 d2x0 d3x0 bad)) (fun d2x0 => Or.elim ezS15 (fun d3x0 => Or.elim ezS11 (fun d4x0 => Or.elim ezS1 (fun d5x0 => _e 272 p2 p7 p13 p16 p22 p24 p26 p29a q0a q1a d0x0 d2x0 d4x0 d5x0 bad) (fun d5x0 => Or.elim ezS5 (fun d6x0 => _e 1 p18 p21 q0a q2a d5x0 d6x0) (fun d6x0 => Or.elim ezS27 (fun d7x0 => _e 273 p1 p2 p7 p13 p22 p24 p26 p29a q1a d0x0 d2x0 d4x0 d6x0 d7x0 bad) (fun d7x0 => _e 274 p18 p21 q0a q2a d3x0 d7x0)))) (fun d4x0 => _e 275 p9 p29 p31 q0a q2a d1x0 d3x0 d4x0)) (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 276 p2 p7 p13 p21 p24 p26 p29 p31 q0a q1a d0x0 d2x0 d3x0 d4x0 bad) (fun d4x0 => _e 277 p2 p3 p7 p9 p11 p15 p21 p24 p26 p29 p30 q0a d1x0 d4x0 bad)))) (fun d1x0 => Or.elim ezS11 (fun d2x0 => Or.elim ezS22 (fun d3x0 => Or.elim ezS28 (fun d4x0 => Or.elim ezS5 (fun d5x0 => _e 278 p1 p3 p9 p11 p23 p29 q0a q2a d3x0 d4x0 d5x0) (fun d5x0 => Or.elim ezS29 (fun d6x0 => _e 279 p26 d1x0 d6x0) (fun d6x0 => _e 280 p1 p2 p7 p11 p13 p21 p23 p24 p29 q1a d3x0 d4x0 d5x0 d6x0 bad))) (fun d4x0 => Or.elim ezS1 (fun d5x0 => Or.elim ezS19 (fun d6x0 => Or.elim ezS30 (fun d7x0 => _e 281 p1 p3 p9 p11 p23 p28 p29 q0a d7x0) (fun d7x0 => _e 282 p2 p7 p13 p16 p24 p26 p29a q0a q1a d2x0 d4x0 d5x0 d6x0 d7x0 bad)) (fun d6x0 => Or.elim ezS31 (fun d7x0 => Or.elim ezS5 (fun d8x0 => _e 283 p1 p3 p11 p23 p29 q0a q2a d3x0 d6x0 d7x0 d8x0) (fun d8x0 => _e 284 p1 p2 p7 p11 p13 p22 p24 p26 p29a q1a d2x0 d4x0 d5x0 d8x0 bad)) (fun d7x0 => _e 285 p2 p7 p11 p13 p16 p22 p24 p26 p29a q0a q1a d2x0 d5x0 d7x0 bad))) (fun d5x0 => Or.elim ezS5 (fun d6x0 => _e 1 p18 p21 q0a q2a d5x0 d6x0) (fun d6x0 => _e 286 p1 p2 p7 p11 p13 p21 p23 p24 p26 p29 q1a d3x0 d4x0 d6x0 bad)))) (fun d3x0 => _e 287 p2 p7 p13 p16 p18 p21 p24 p26 p29a q0a q1a d1x0 d2x0 d3x0 bad)) (fun d2x0 => _e 288 p2 p3 p7 p11 p15 p16 p18 p21 p24 p26 p29 p30 q0a d2x0 bad)))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS2 (fun d0x0 => _e 4 p8 p16 q0a d0x0) (fun d0x0 => Or.elim ezS21 (fun d1x0 => Or.elim ezS5 (fun d2x0 => _e 120 p8 p9 p23 p29 p31 q0a d1x0 d2x0) (fun d2x0 => Or.elim ezS23 (fun d3x0 => Or.elim ezS15 (fun d4x0 => _e 121 p8 p9 p23 p29 p31 q0a d3x0 d4x0) (fun d4x0 => Or.elim ezS24 (fun d5x0 => Or.elim ezS18 (fun d6x0 => _e 122 p8 p9 p23 p29 p31 q0a d5x0 d6x0) (fun d6x0 => Or.elim ezS32 (fun d7x0 => Or.elim ezS13 (fun d8x0 => _e 123 p8 p9 p23 p29 p31 q0a d7x0 d8x0) (fun d8x0 => Or.elim ezS33 (fun d9x0 => Or.elim ezS34 (fun d10x0 => _e 124 p8 p9 p23 p29 p31 q0a d9x0 d10x0) (fun d10x0 => Or.elim ezS35 (fun d11x0 => Or.elim ezS20 (fun d12x0 => _e 125 p8 p9 p23 p29 p31 q0a d11x0 d12x0) (fun d12x0 => Or.elim ezS36 (fun d13x0 => Or.elim ezS37 (fun d14x0 => _e 126 p8 p9 p23 p29 p31 q0a d13x0 d14x0) (fun d14x0 => Or.elim ezS38 (fun d15x0 => _e 289 p2 p9 p11 p15 p21 p23 p24 p26 p29 p31 q0a q1a q2 d15x0 bad) (fun d15x0 => _e 290 p2 p11 p15 p21 p23 p24 p26 p29 p31 q0a q1a q2 d14x0 d15x0 bad))) (fun d13x0 => Or.elim ezS22 (fun d14x0 => _e 291 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d11x0 d14x0 bad) (fun d14x0 => _e 292 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d11x0 d14x0 bad)))) (fun d11x0 => Or.elim ezS22 (fun d12x0 => _e 293 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d9x0 d12x0 bad) (fun d12x0 => _e 294 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d9x0 d12x0 bad)))) (fun d9x0 => Or.elim ezS22 (fun d10x0 => _e 295 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d7x0 d10x0 bad) (fun d10x0 => _e 296 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d7x0 d10x0 bad)))) (fun d7x0 => Or.elim ezS22 (fun d8x0 => _e 297 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d5x0 d8x0 bad) (fun d8x0 => Or.elim ezS13 (fun d9x0 => _e 298 p2 p3 p15 p21 p24 p26 p29 p30 p31 q0a q2 d5x0 d8x0 d9x0 bad) (fun d9x0 => _e 299 p2 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d7x0 d8x0 d9x0 bad))))) (fun d5x0 => Or.elim ezS22 (fun d6x0 => _e 300 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d3x0 d6x0 bad) (fun d6x0 => Or.elim ezS18 (fun d7x0 => Or.elim ezS11 (fun d8x0 => _e 301 p2 p13 p21 p24 p26 p29 p31 q0a q1a q2 d4x0 d5x0 d6x0 d8x0 bad) (fun d8x0 => _e 147 p8 p9 p29 p31 q0a d3x0 d7x0 d8x0)) (fun d7x0 => Or.elim ezS11 (fun d8x0 => _e 302 p2 p13 p21 p24 p26 p29 p31 q0a q1a q2 d5x0 d6x0 d7x0 d8x0 bad) (fun d8x0 => _e 303 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d3x0 d8x0 bad)))))) (fun d3x0 => Or.elim ezS22 (fun d4x0 => _e 304 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d1x0 d4x0 bad) (fun d4x0 => Or.elim ezS15 (fun d5x0 => Or.elim ezS11 (fun d6x0 => _e 305 p2 p13 p21 p24 p26 p29 p31 q0a q1a q2 d2x0 d3x0 d4x0 d6x0 bad) (fun d6x0 => _e 152 p8 p9 p29 p31 q0a d1x0 d5x0 d6x0)) (fun d5x0 => Or.elim ezS11 (fun d6x0 => _e 306 p2 p13 p21 p24 p26 p29 p31 q0a q1a q2 d3x0 d4x0 d5x0 d6x0 bad) (fun d6x0 => _e 307 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d1x0 d6x0 bad)))))) (fun d1x0 => Or.elim ezS22 (fun d2x0 => Or.elim ezS28 (fun d3x0 => _e 308 p2 p9 p11 p15 p21 p23 p24 p26 p29 q0a q1a q2 d2x0 d3x0 bad) (fun d3x0 => _e 309 p1 p2 p11 p15 p21 p23 p24 p26 p29 q1a q2 d0x0 d2x0 d3x0 bad)) (fun d2x0 => Or.elim ezS28 (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 310 p2 p13 p21 p24 p26 p29 p31 q0a q1a q2 d0x0 d1x0 d2x0 d4x0 bad) (fun d4x0 => _e 311 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d3x0 d4x0 bad)) (fun d3x0 => Or.elim ezS39 (fun d4x0 => Or.elim ezS11 (fun d5x0 => _e 312 p2 p13 p18 p21 p24 p26 p29a q0a q1a q2 d0x0 d2x0 d3x0 d5x0 bad) (fun d5x0 => _e 313 p2 p9 p11 p15 p21 p24 p26 p29 q0a q1a q2 d0x0 d4x0 d5x0 bad)) (fun d4x0 => _e 314 p2 p9 p11 p15 p21 p24 p26 p29 p31 q0a q1a q2 d0x0 d4x0 bad)))))
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b:=by clear * - cas three base hG hj hv hh;omega
   exact _e 315 p3 p11 p15 p16 p18 p21 p23 p24 p26 p29 p30 q0 q2 q3a bad
  .have q0:0 <= i-1:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i+1:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= b-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -b+1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS22 (fun d0x0 => Or.elim ezS31 (fun d1x0 => Or.elim ezS2 (fun d2x0 => _e 316 p3 p8 p9 p11 p23 p29 q0a q3 d0x0 d1x0 d2x0) (fun d2x0 => Or.elim ezS28 (fun d3x0 => Or.elim ezS5 (fun d4x0 => _e 317 p3 p8 p9 p11 p23 p29 q0a q3 d0x0 d3x0 d4x0) (fun d4x0 => _e 318 p9 p11 p15 p21 p23 p24 p26 p29 q0 q1a q2 q3a d0x0 d4x0 bad)) (fun d3x0 => _e 319 p11 p15 p21 p23 p24 p26 p29 q0 q1a q2 q3a d0x0 d2x0 d3x0 bad))) (fun d1x0 => _e 320 p11 p15 p16 p18 p21 p24 p26 p29 q0 q1a q2 q3a d0x0 d1x0 bad)) (fun d0x0 => Or.elim ezS2 (fun d1x0 => Or.elim ezS26 (fun d2x0 => _e 321 p3 p8 p15 p18 p21 p24 p26 p29 p30 q0 q3a d0x0 d1x0 d2x0 bad) (fun d2x0 => Or.elim ezS28 (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 322 p13 p16 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d2x0 d4x0 bad) (fun d4x0 => _e 323 p8 p9 p29 p31 q0a d1x0 d3x0 d4x0)) (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 324 p13 p16 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d3x0 d4x0 bad) (fun d4x0 => _e 325 p3 p11 p15 p16 p18 p21 p24 p26 p29 p30 q0 q2 q3a d4x0 bad)))) (fun d1x0 => Or.elim ezS21 (fun d2x0 => Or.elim ezS15 (fun d3x0 => Or.elim ezS5 (fun d4x0 => _e 326 p3 p8 p15 p21 p23 p24 p26 p29 p30 q0 q3a d0x0 d2x0 d4x0 bad) (fun d4x0 => Or.elim ezS11 (fun d5x0 => _e 327 p13 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d4x0 d5x0 bad) (fun d5x0 => _e 328 p8 p9 p29 p31 q0a d2x0 d3x0 d5x0))) (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 329 p13 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d0x0 d3x0 d4x0 bad) (fun d4x0 => _e 330 p3 p9 p11 p15 p21 p24 p26 p29 p30 q0 q2 q3a d2x0 d4x0 bad))) (fun d2x0 => Or.elim ezS26 (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 331 p13 p18 p21 p24 p26 p31 q0 q1a q2 q3a d0x0 d1x0 d2x0 d4x0 bad) (fun d4x0 => _e 332 p3 p9 p11 p15 p21 p24 p26 p29 p30 q0 q2 q3a d3x0 d4x0 bad)) (fun d3x0 => Or.elim ezS28 (fun d4x0 => Or.elim ezS11 (fun d5x0 => _e 333 p13 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d1x0 d3x0 d5x0 bad) (fun d5x0 => _e 334 p3 p9 p11 p15 p21 p24 p26 p29 p30 q0 q2 q3a d4x0 d5x0 bad)) (fun d4x0 => Or.elim ezS11 (fun d5x0 => _e 335 p13 p18 p21 p24 p26 p29a q0 q1a q2 q3a d0x0 d1x0 d4x0 d5x0 bad) (fun d5x0 => _e 336 p11 p15 p21 p24 p26 p29 p30 p31 q0 q1a q2 q3a d1x0 d5x0 bad))))))
  .have q0:0 <= i:=by clear * - cas three base hG hj hv hh;omega
   have q0a:0 <= -i:=by clear * - cas three base hG hj hv hh;omega
   have q1:0 <= v-1:=by clear * - cas three base hG hj hv hh;omega
   have q1a:0 <= -v+1:=by clear * - cas three base hG hj hv hh;omega
   have q2:0 <= e-1:=by clear * - cas three base hG hj hv hh;omega
   have q2a:0 <= -e+1:=by clear * - cas three base hG hj hv hh;omega
   have q3:0 <= a-1:=by clear * - cas three base hG hj hv hh;omega
   have q3a:0 <= -a+1:=by clear * - cas three base hG hj hv hh;omega
   have q4:0 <= 2*k-w-4:=by clear * - cas three base hG hj hv hh;omega
   have q5:0 <= r-1:=by clear * - cas three base hG hj hv hh;omega
   exact Or.elim ezS2 (fun d0x0 => _e 65 p8 p18 q0a q3 d0x0) (fun d0x0 => Or.elim ezS22 (fun d1x0 => Or.elim ezS1 (fun d2x0 => _e 337 p2 p11 p15 p23 p24 p26 p29 q0a q1a q2 q3 d0x0 d1x0 d2x0 bad) (fun d2x0 => _e 13 p21 q3a d2x0)) (fun d1x0 => Or.elim ezS28 (fun d2x0 => Or.elim ezS1 (fun d3x0 => Or.elim ezS5 (fun d4x0 => Or.elim ezS11 (fun d5x0 => _e 338 p1 p2 p13 p22 p24 p26 p29a p30 q1 q2 d0x0 d1x0 d3x0 d5x0 bad) (fun d5x0 => _e 339 p8 p29 p31 q0a q3 d2x0 d4x0 d5x0)) (fun d4x0 => Or.elim ezS26 (fun d5x0 => Or.elim ezS15 (fun d6x0 => Or.elim ezS11 (fun d7x0 => _e 340 p1 p2 p13 p22 p24 p26 p29a p30 q1 q2 d1x0 d3x0 d4x0 d7x0 bad) (fun d7x0 => _e 341 p8 p29 p31 q0a q3 d5x0 d6x0 d7x0)) (fun d6x0 => Or.elim ezS21 (fun d7x0 => Or.elim ezS18 (fun d8x0 => _e 342 p2 p8 p15 p24 p26 p29 p30 q0a q1 q3 d1x0 d3x0 d7x0 d8x0 bad) (fun d8x0 => Or.elim ezS23 (fun d9x0 => _e 343 p1 p2 p11 p15 p24 p26 p29 p30 q1 q2 q3 d1x0 d3x0 d9x0 bad) (fun d9x0 => _e 344 p1 p2 p11 p15 p24 p26 p29 p30 q1a q2 q3 d3x0 d8x0 d9x0 bad))) (fun d7x0 => Or.elim ezS39 (fun d8x0 => _e 345 p1 p2 p11 p15 p24 p26 p29 q1a q2 q3 d3x0 d6x0 d7x0 d8x0 bad) (fun d8x0 => _e 346 p1 p2 p11 p15 p24 p26 p29 p30 q1 q2 q3 d3x0 d5x0 d8x0 bad)))) (fun d5x0 => Or.elim ezS39 (fun d6x0 => Or.elim ezS11 (fun d7x0 => _e 347 p1 p2 p13 p22 p24 p26 p29a q1a q2 d1x0 d3x0 d4x0 d5x0 d7x0 bad) (fun d7x0 => _e 348 p2 p11 p15 p24 p26 p29 q0a q1a q2 q3 d2x0 d3x0 d6x0 d7x0 bad)) (fun d6x0 => _e 349 p1 p2 p11 p15 p24 p26 p29 p30 q1 q2 q3 d2x0 d3x0 d6x0 bad)))) (fun d3x0 => _e 13 p21 q3a d3x0)) (fun d2x0 => Or.elim ezS39 (fun d3x0 => Or.elim ezS11 (fun d4x0 => _e 350 p1 p2 p13 p21 p24 p26 p29a q1a q2 q3a d0x0 d1x0 d2x0 d4x0 bad) (fun d4x0 => _e 351 p2 p11 p15 p21 p24 p26 p29 q0a q1a q2 q3 d0x0 d3x0 d4x0 bad)) (fun d3x0 => _e 352 p1 p2 p11 p15 p21 p24 p26 p29 p30 q1 q2 q3a d0x0 d3x0 bad))))
end ProximityPrize.SubmissionBinaryLower.T60
end
