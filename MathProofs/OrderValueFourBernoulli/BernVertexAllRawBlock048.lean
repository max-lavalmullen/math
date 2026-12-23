import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011010010000 : BernAllVtxCert := (.splitE (.splitP (.vertex 2130182143) (.splitQ (.vertex 1593311231) (.vertex 519569407))) (.splitP (.vertex 2130182143) (.splitQ (.vertex 1593311231) (.vertex 385351679))))
theorem AllVertexPart_r011010010000 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010010000 _ (by decide +kernel)
#print axioms AllVertexPart_r011010010000
private def cert_AllVertexPart_r0110100100010 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.vertex 1073741823)) (.splitQ (.vertex 1610612735) (.vertex 536870911)))
theorem AllVertexPart_r0110100100010 : eq4AllCover ⟨⟨70368744177664,87960930222080⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110100100010 _ (by decide +kernel)
#print axioms AllVertexPart_r0110100100010
private def cert_AllVertexPart_r0110100100011 : BernAllVtxCert := (.splitP (.splitQ (.vertex 2147483647) (.vertex 3221225471)) (.splitQ (.vertex 3758096383) (.vertex 536870911)))
theorem AllVertexPart_r0110100100011 : eq4AllCover ⟨⟨87960930222080,105553116266496⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110100100011 _ (by decide +kernel)
#print axioms AllVertexPart_r0110100100011
end FourBernoulliIntervals
