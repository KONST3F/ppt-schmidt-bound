import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,31/2048,105/128,3157/3840,265/512,135/256⟩ := coverOfChecked ⟨decode "XBDcbDbbBDcbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨15/1024,31/2048,3157/3840,791/960,265/512,135/256⟩ := coverOfChecked ⟨decode "XBDbbbBDbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨15/1024,31/2048,105/128,791/960,265/512,135/256⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨31/2048,1/64,105/128,791/960,265/512,135/256⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
theorem frontier113 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,265/512,135/256⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
theorem frontier114 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,135/256,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
