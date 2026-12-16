import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,15/32,125/256⟩ := coverOfChecked ⟨decode "BDXabXaaDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,791/960,133/160,125/256,65/128⟩ := coverOfChecked ⟨decode "DXBbbBDaabXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨17/1024,9/512,791/960,133/160,125/256,65/128⟩ := coverOfChecked ⟨decode "DXaab", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,125/256,65/128⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier169 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,15/32,65/128⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
