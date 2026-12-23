import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000010101 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 536607743) (.splitZ (.vertex 511441919) .sym)) .sym) (.splitP (.splitQ (.vertex 519830527) (.splitZ (.vertex 519830527) .sym)) .sym))
theorem AllVertexPart_r011000010101 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010101 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010101
private def cert_AllVertexPart_r01100001011 : BernAllVtxCert := (.splitZ (.vertex 510915583) (.vertex 528217087))
theorem AllVertexPart_r01100001011 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001011 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001011
private def cert_AllVertexPart_r01100001100 : BernAllVtxCert := (.splitZ (.splitE (.vertex 519569407) (.splitP (.vertex 1056440319) (.splitQ (.vertex 1593311231) (.vertex 519569407)))) (.vertex 536870911))
theorem AllVertexPart_r01100001100 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001100 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001100
end FourBernoulliIntervals
