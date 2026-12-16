import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,31/2048,49/60,105/128,265/512,135/256⟩ := coverOfChecked ⟨decode "DbXBcDcbBcDcb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨31/2048,1/64,49/60,3143/3840,265/512,135/256⟩ := coverOfChecked ⟨decode "XBbDbbBbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨31/2048,1/64,3143/3840,105/128,265/512,135/256⟩ := coverOfChecked ⟨decode "XBDbbcBDbbc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨31/2048,1/64,49/60,105/128,265/512,135/256⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier111 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,265/512,135/256⟩ := joinCovers .beta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
