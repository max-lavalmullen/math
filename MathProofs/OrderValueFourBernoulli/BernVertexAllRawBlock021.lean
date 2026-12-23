import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000010000 : BernAllVtxCert := (.splitE (.splitP (.vertex 519569407) (.splitQ (.vertex 519568383) (.vertex 519566335))) (.splitP (.splitQ (.vertex 385351679) (.vertex 385351679)) (.splitQ (.vertex 385351679) (.splitZ (.vertex 385351679) (.vertex 519567359)))))
theorem AllVertexPart_r011000010000 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010000 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010000
private def cert_AllVertexPart_r01100001000100 : BernAllVtxCert := (.splitQ (.vertex 536870911) (.splitZ (.vertex 511178751) (.vertex 528480255)))
theorem AllVertexPart_r01100001000100 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨140737488355328,158329674399744⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001000100 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001000100
private def cert_AllVertexPart_r011000010001010 : BernAllVtxCert := (.splitZ (.vertex 519306239) (.vertex 536607743))
theorem AllVertexPart_r011000010001010 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨158329674399744,175921860444160⟩,⟨140737488355328,158329674399744⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010001010 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010001010
end FourBernoulliIntervals
