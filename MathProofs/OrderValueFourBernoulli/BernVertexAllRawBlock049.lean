import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011010010010 : BernAllVtxCert := (.splitE (.splitP .sym (.vertex 511178751)) (.vertex 1048049663))
theorem AllVertexPart_r011010010010 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010010010 _ (by decide +kernel)
#print axioms AllVertexPart_r011010010010
private def cert_AllVertexPart_r011010010011 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 528480255) .sym)) (.splitP .sym (.splitQ (.splitZ (.vertex 536870911) (.vertex 2675963903)) .sym)))
theorem AllVertexPart_r011010010011 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010010011 _ (by decide +kernel)
#print axioms AllVertexPart_r011010010011
private def cert_AllVertexPart_r011010010100 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 1593310207) (.vertex 385088511)) (.splitQ (.vertex 1593048063) (.vertex 519306239))) (.vertex 1593048063))
theorem AllVertexPart_r011010010100 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010010100 _ (by decide +kernel)
#print axioms AllVertexPart_r011010010100
end FourBernoulliIntervals
